-- Prove2me | Definitions.hex_b4.hex_88.Def_CCT_SPC_U1
-- name    : CCT_SPC_U1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T10:46:43.903753+00:00
-- url     : https://prove2.me/theorems/b4884c7b-1324-5cad-9780-0d56f66aa8e2
-- title:
--   Schedule-and-packing word program, support unit 1
-- statement:
--   Support unit 1 of the verified realisation of the rooted schedule of Section 4 (with the packed joint oracle calls of Section 4.1) as a word program, used to prove `schedule_and_packing_realization`. It bundles the Lean modules `SPS1`, `SPS2`, `SPS3`, `SPS4`, `SPS5`, `SPS6` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 4 (the schedule: scales, probes, conditioning tests, batches) and Section 4.1 (packing joint oracle calls); verified word-program implementation.

import Definitions.hex_48.hex_cc.Def_CCT_SPB_U0

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

theorem sps_exec_mono {W : ℕ} (P : List TrulySubcubicAPSP.Instr) :
    ∀ (t pc : ℕ) (m : ℤ → BitVec W) (x : Bool × (ℤ → BitVec W)),
      TrulySubcubicAPSP.exec P t pc m = some x → ∀ k, TrulySubcubicAPSP.exec P (t + k) pc m = some x := by
  intro t
  induction t with
  | zero => intro pc m x h; simp [TrulySubcubicAPSP.exec] at h
  | succ t ih =>
    intro pc m x h k
    rw [show t + 1 + k = (t + k) + 1 by omega]
    cases hP : P.getD pc .reject <;> simp only [TrulySubcubicAPSP.exec, hP] at h ⊢ <;>
      first | exact h | exact ih _ _ _ h k

theorem sps_exec_det {W : ℕ} (P : List TrulySubcubicAPSP.Instr) (m0 : ℤ → BitVec W)
    (t1 t2 : ℕ) (x1 x2 : Bool × (ℤ → BitVec W))
    (h1 : TrulySubcubicAPSP.exec P t1 0 m0 = some x1) (h2 : TrulySubcubicAPSP.exec P t2 0 m0 = some x2) :
    x1 = x2 := by
  rcases le_total t1 t2 with h | h
  · have := sps_exec_mono P t1 0 m0 x1 h1 (t2 - t1)
    rw [show t1 + (t2 - t1) = t2 by omega, h2] at this
    exact (Option.some.inj this).symm
  · have := sps_exec_mono P t2 0 m0 x2 h2 (t1 - t2)
    rw [show t2 + (t1 - t2) = t1 by omega, h1] at this
    exact Option.some.inj this

theorem sps_tfOf_eq {PT : List TrulySubcubicAPSP.Instr} {W : ℕ} {Gp : IntegerInput} {r L d ticks : ℕ}
    {m : ℤ → BitVec W} (h : BBRun PT W Gp r L d ticks m) :
    tfOf PT W Gp r L d = wordShore m (twords Gp r d L).length Gp.n := by
  have hex : ∃ p : ℕ × (ℤ → BitVec W), BBRun PT W Gp r L d p.1 p.2 := ⟨(ticks, m), h⟩
  unfold tfOf
  rw [dif_pos hex]
  have hs := hex.choose_spec
  unfold BBRun at hs h
  have := sps_exec_det PT _ _ _ _ _ hs h
  rw [show hex.choose.2 = m from congrArg Prod.snd this]

theorem sps_toInt_one {W : ℕ} (hW : 2 ≤ W) (b : BitVec W) : b.toInt = 1 ↔ b.toNat = 1 := by
  have hlt := b.isLt
  have h4 : (4 : ℕ) ≤ 2 ^ W := by
    calc (4 : ℕ) = 2 ^ 2 := by norm_num
      _ ≤ 2 ^ W := Nat.pow_le_pow_right (by norm_num) hW
  rw [BitVec.toInt_eq_toNat_cond]
  split_ifs with hc <;> omega

theorem sps_mem_tfOf {PT : List TrulySubcubicAPSP.Instr} {W : ℕ} (hW : 2 ≤ W) {Gp : IntegerInput}
    {r L d ticks : ℕ} {m : ℤ → BitVec W} (h : BBRun PT W Gp r L d ticks m) (v : ℕ) (hv : v < Gp.n) :
    v ∈ tfOf PT W Gp r L d ↔ (m (((twords Gp r d L).length + v : ℕ) : ℤ)).toInt = 1 := by
  rw [sps_tfOf_eq h, sps_toInt_one hW]
  simp [wordShore, hv]

theorem sps_tfOf_sub {PT : List TrulySubcubicAPSP.Instr} {W : ℕ} {Gp : IntegerInput} {r L d : ℕ} :
    tfOf PT W Gp r L d ⊆ Finset.range Gp.n := by
  unfold tfOf
  split_ifs
  · intro v hv; simp only [wordShore, Finset.mem_filter] at hv; exact hv.1
  · exact Finset.empty_subset _

def sParts (T : ℕ → ℕ) (Mz : ℕ) (so : SOut) : ℕ :=
  flowVolume so.trace + so.trace.length + (Mz + 1) * so.stg + (so.bb.map fun p => bbCost (T p.2) Mz).sum

theorem sps_flowVolume_append (a b : List IntegerQuery) :
    flowVolume (a ++ b) = flowVolume a + flowVolume b := by
  simp [flowVolume, List.map_append, List.sum_append]

theorem sps_sParts_app (T : ℕ → ℕ) (Mz : ℕ) (a b : SOut) :
    sParts T Mz (a.app b) = sParts T Mz a + sParts T Mz b := by
  simp only [sParts, SOut.app, sps_flowVolume_append, List.length_append, List.map_append,
    List.sum_append]
  ring

theorem sps_sParts_nil (T : ℕ → ℕ) (Mz : ℕ) : sParts T Mz SOut.nil = 0 := by
  simp [sParts, SOut.nil, flowVolume]

theorem sps_scaleCost (so : SOut) (T : ℕ → ℕ) (Mz : ℕ) : scaleCost so T Mz = sParts T Mz so + 1 := rfl

theorem sps_app_nil (a : SOut) : a.app SOut.nil = a := by
  cases a; simp [SOut.app, SOut.nil]

theorem sps_app_trace (a b : SOut) : (a.app b).trace = a.trace ++ b.trace := rfl
theorem sps_app_cands (a b : SOut) : (a.app b).cands = a.cands ++ b.cands := rfl

theorem sps_bestOf_append (c : ℕ × List ℕ) (xs ys : List (ℕ × List ℕ)) :
    bestOf c (xs ++ ys) = bestOf (bestOf c xs) ys := by
  simp [bestOf, List.foldl_append]

theorem sps_bestOf_le (c : ℕ × List ℕ) (xs : List (ℕ × List ℕ)) : (bestOf c xs).1 ≤ c.1 := by
  unfold bestOf
  induction xs generalizing c with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons]
    refine le_trans (ih _) ?_
    split_ifs with h
    · exact h.le
    · exact le_rfl

def stJ (Tf : ℕ → Finset ℕ) (n r d : ℕ) (A : Finset ℕ) : Finset ℕ :=
  if 1 < max 1 (d / 2) then Tf (max 1 (d / 2)) ∩ regionS n r A else regionS n r A

noncomputable def stageHead (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ)
    (Gp : IntegerInput) (r L d : ℕ) (A : Finset ℕ) : SOut :=
  if regionS Gp.n r A = ∅ then ⟨[], [], 1, []⟩ else
  if ¬ testPass O Gp r A d L then ⟨[testQ Gp r A d L], [], 1, []⟩ else
  ⟨testQ Gp r A d L :: (if listOf Gp.n (stJ Tf Gp.n r d A) = [] then ([], [])
      else batchRes O Gp r A (listOf Gp.n (stJ Tf Gp.n r d A)) L).1,
    (if listOf Gp.n (stJ Tf Gp.n r d A) = [] then ([], [])
      else batchRes O Gp r A (listOf Gp.n (stJ Tf Gp.n r d A)) L).2, 1,
    if 1 < max 1 (d / 2) then [(L, max 1 (d / 2))] else []⟩

noncomputable def stCont (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r L d : ℕ) (A : Finset ℕ) : Prop :=
  regionS Gp.n r A ≠ ∅ ∧ testPass O Gp r A d L ∧ 1 < max 1 (d / 2)

noncomputable instance (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r L d : ℕ) (A : Finset ℕ) :
    Decidable (stCont O Gp r L d A) := by unfold stCont; infer_instance

theorem sps_stageGo_succ (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ)
    (Gp : IntegerInput) (r L f d : ℕ) (A : Finset ℕ) :
    stageGo O Tf Gp r L (f + 1) d A = (stageHead O Tf Gp r L d A).app
      (if stCont O Gp r L d A then stageGo O Tf Gp r L f (max 1 (d / 2)) (A ∪ stJ Tf Gp.n r d A)
       else SOut.nil) := by
  rw [stageGo]
  unfold stageHead stCont stJ batchRes
  by_cases h1 : regionS Gp.n r A = ∅
  · simp [h1, sps_app_nil]
  · by_cases h2 : testPass O Gp r A d L
    · by_cases h3 : 1 < max 1 (d / 2)
      · simp only [h1, h2, h3, if_false, if_true, not_true_eq_false, ne_eq, not_false_eq_true,
          and_self]
      · simp only [h1, h2, h3, if_false, not_true_eq_false, ne_eq, not_false_eq_true, and_false]
    · simp [h1, h2, sps_app_nil]

theorem sps_stageHead_stg (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ)
    (Gp : IntegerInput) (r L d : ℕ) (A : Finset ℕ) : (stageHead O Tf Gp r L d A).stg = 1 := by
  unfold stageHead; split_ifs <;> rfl

theorem sps_ValB_mono {W : ℕ} {G : IntegerInput} {a b : ℕ} (h : ValB W G b) (hab : a ≤ b) :
    ValB W G a := by
  unfold ValB at *
  refine lt_of_le_of_lt ?_ h
  gcongr

theorem sps_ws_mono {W wB a b : ℕ} (h : (wB * b) ^ 4 < 2 ^ (W - 4)) (hab : a ≤ b) :
    (wB * a) ^ 4 < 2 ^ (W - 4) := by
  refine lt_of_le_of_lt ?_ h
  gcongr

theorem sps_IncAt_keep {A A' : ISt} {c : ℕ × List ℕ} (h : IncAt A c)
    (h1 : A'.v gBV = A.v gBV) (h2 : A'.v gBP = A.v gBP) (h3 : A'.v gBL = A.v gBL)
    (hfp : fpOf A ≤ fpOf A') (he : ∀ j < fpOf A, A'.e j = A.e j) : IncAt A' c := by
  obtain ⟨q1, q2, q3, q4, q5⟩ := h
  refine ⟨by rw [h1, q1], by rw [h3, q2], by rw [h2]; exact q3, by rw [h2]; omega, ?_⟩
  intro j hj
  rw [h2, he _ (by omega), q5 j hj]

theorem sps_GpAt_keep {A A' : ISt} {G : IntegerInput} {r : ℕ} (h : GpAt A G r)
    (hv : A'.v gN = A.v gN ∧ A'.v gR = A.v gR)
    (ha : ∀ t : Fin NA, t = aPT ∨ t = aPH ∨ t = aPC ∨ t = aMA → A'.a t = A.a t)
    (hg : ∀ s < 6, A'.a aG s = A.a aG s) : GpAt A' G r := by
  obtain ⟨hn, hr, hm, hM, htc, hns, hd0, hL0, harc, hmass⟩ := h
  refine ⟨by rw [hv.1, hn], by rw [hv.2, hr], by rw [hg sM' (by decide)]; exact hm,
    by rw [hg sMS (by decide)]; exact hM, by rw [hg sTC (by decide)]; exact htc,
    by rw [hg sNS (by decide)]; exact hns, by rw [hg sD0 (by decide)]; exact hd0,
    by rw [hg sL0 (by decide)]; exact hL0, ?_, ?_⟩
  · intro j hj
    rw [ha aPT (by simp), ha aPH (by simp), ha aPC (by simp)]
    exact harc j hj
  · intro v hv'
    rw [ha aMA (by simp)]; exact hmass v hv'

theorem sps_GpAt_of_Keep {A A' : ISt} {G : IntegerInput} {r : ℕ} (h : GpAt A G r) (hk : ChenCapacityTerminals.Exact.SPI.Keep A A') :
    GpAt A' G r :=
  sps_GpAt_keep h ⟨hk.2.2.2.1, hk.2.2.2.2.1⟩ hk.2.1 hk.2.2.1

theorem sps_Keep_trans {A B C : ISt} (h1 : ChenCapacityTerminals.Exact.SPI.Keep A B) (h2 : ChenCapacityTerminals.Exact.SPI.Keep B C) : ChenCapacityTerminals.Exact.SPI.Keep A C := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8, b9⟩ := h2
  refine ⟨le_trans a1 b1, fun t ht => by rw [b2 t ht, a2 t ht], fun s hs => by rw [b3 s hs, a3 s hs],
    by rw [b4, a4], by rw [b5, a5], by rw [b6, a6], by rw [b7, a7], by rw [b8, a8], by rw [b9, a9]⟩

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def sI : Fin NV := 0
def sC : Fin NV := 1
def sONE : Fin NV := 2
def sX : Fin NV := 3
def sY : Fin NV := 4
def sD : Fin NV := 5
def sU : Fin NV := 6
def sP : Fin NV := 7
def sQ : Fin NV := 8
def sT : Fin NV := 9
def sCNT : Fin NV := 10
def sZ : Fin NV := 11
def sG : Fin NV := 12
def sCL : Fin NV := 13
def sV : Fin NV := 14

theorem sps_InR_of_lt {z : ℤ} (h0 : 0 ≤ z) (h1 : z < 2 ^ (W - 1)) : ChenCapacityTerminals.Exact.SPI.InR W z := spi_InR_of_nn h0 h1

theorem sps_lt_of_win {k : ℕ} (h : Win W k) : (k : ℤ) < 2 ^ (W - 1) := by
  unfold Win at h
  have : (100 + 32 * k + 32 : ℕ) ≤ 2 ^ (W - 1) := h
  have h2 : ((100 + 32 * k + 32 : ℕ) : ℤ) ≤ ((2 ^ (W - 1) : ℕ) : ℤ) := by exact_mod_cast this
  push_cast at h2; omega

theorem sps_InR_win {k : ℕ} (h : Win W k) : ChenCapacityTerminals.Exact.SPI.InR W (k : ℤ) :=
  sps_InR_of_lt (by positivity) (sps_lt_of_win h)

theorem sps_win_mono {j k : ℕ} (h : Win W k) (hjk : j ≤ k) : Win W j := by
  unfold Win at *; omega

def ScanInv (A : ISt) (cnt : Fin NV) (sc : List (Fin NV)) (tgt : Fin NA) (F Gc : ℕ → ℤ) (k : ℕ)
    (tr : List IntegerQuery) (B : ISt) : Prop :=
  tr = [] ∧ B.e = A.e ∧ (∀ s, s ≠ tgt → B.a s = A.a s) ∧
  (∀ j, B.a tgt j = if j < k then F j else A.a tgt j) ∧
  B.v cnt = A.v cnt + ∑ j ∈ Finset.range k, Gc j ∧
  ∀ x, x ∉ sc → x ≠ cnt → x ≠ sI → x ≠ sC → B.v x = A.v x

theorem sps_scan (hW : 1 ≤ W) (lim cnt : Fin NV) (sc : List (Fin NV)) (tgt : Fin NA)
    (F Gc : ℕ → ℤ) (body : HS) (N : ℕ) (hN : (N : ℤ) ≤ 2 ^ (W - 1)) (cb : ℕ) (A : ISt)
    (hI : sI ∉ sc) (hC : sC ∉ sc) (hOne : sONE ∉ sc) (hlim : lim ∉ sc) (hcnt : cnt ∉ sc)
    (hlc : lim ≠ cnt) (hoc : sONE ≠ cnt) (hci : cnt ≠ sI) (hcc : cnt ≠ sC)
    (hli : lim ≠ sI) (hlC : lim ≠ sC)
    (hNv : A.v lim = N) (hone : A.v sONE = 1)
    (hbody : ∀ k < N, ∀ B : ISt, ScanInv A cnt sc tgt F Gc k [] B → B.v sI = k → B.v sONE = 1 →
      XR W O body B cb (fun tr B' => tr = [] ∧ B'.e = B.e ∧ (∀ s, s ≠ tgt → B'.a s = B.a s) ∧
        (∀ j, B'.a tgt j = if j = k then F k else B.a tgt j) ∧ B'.v cnt = B.v cnt + Gc k ∧
        ∀ x, x ∉ sc → x ≠ cnt → B'.v x = B.v x)) :
    XR W O (hfor sI sC lim sONE body) A (N * (cb + 7) + 10)
      (ScanInv A cnt sc tgt F Gc N) := by
  have H := spi_hfor (O := O) hW sI sC lim sONE (by decide) hli hlC (by decide) (by decide) body N hN
    (fun _ => cb) (ScanInv A cnt sc tgt F Gc) A hNv hone ?_ ?_ ?_
  · simpa [Finset.sum_const, Finset.card_range] using H
  · intro k tr B w hB
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
    refine ⟨⟨h1, h2, h3, h4, ?_, ?_⟩, ⟨h1, h2, h3, h4, ?_, ?_⟩⟩
    · simp [hci, h5]
    · intro x a b c d; simp [c, h6 x a b c d]
    · simp [hcc, h5]
    · intro x a b c d; simp [d, h6 x a b c d]
  · refine ⟨rfl, rfl, fun _ _ => rfl, fun j => by simp, by simp, fun _ _ _ _ _ => rfl⟩
  · intro k hk tr B hB hi hc ho
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hB
    subst h1
    refine XR.mono (hbody k hk B ⟨rfl, h2, h3, h4, h5, h6⟩ hi ho) le_rfl ?_
    rintro tr' B' ⟨rfl, q2, q3, q4, q5, q6⟩
    refine ⟨⟨rfl, by rw [q2, h2], fun s hs => by rw [q3 s hs, h3 s hs], fun j => ?_, ?_, ?_⟩,
      by rw [q6 sI hI hci.symm, hi], by rw [q6 sC hC hcc.symm, hc], by rw [q6 sONE hOne hoc, ho]⟩
    · rw [q4 j, h4 j]
      by_cases hj : j = k
      · subst hj; simp
      · by_cases hj2 : j < k
        · simp [hj, hj2, show j < k + 1 by omega]
        · simp [hj, hj2, show ¬ j < k + 1 by omega]
    · rw [q5, h5, Finset.sum_range_succ]; ring
    · intro x a b c d; rw [q6 x a b, h6 x a b c d]

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem sps_InR_one (hW : 2 ≤ W) : ChenCapacityTerminals.Exact.SPI.InR W 1 := by
  have : (2 : ℤ) ≤ 2 ^ (W - 1) := by
    calc (2 : ℤ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ (W - 1) := pow_le_pow_right₀ (by norm_num) (by omega)
  constructor <;> omega

def candS : HS := seqs [.aget sX aA sI, .sub sQ sX sONE, .ite sQ (.setc sY 1) .skip]
def rbBase : HS :=
  seqs [.setc sY 0, .sub sU sI gR, .ite sU candS (seqs [.sub sU gR sI, .ite sU candS .skip])]

theorem sps_rbBase (hW : 1 ≤ W) (k r : ℕ) (B : ISt) (hk : B.v sI = k) (hwin : Win W k)
    (hr : B.v gR = r) (hrw : Win W r) (hone : B.v sONE = 1)
    (hA : B.a aA k = 0 ∨ B.a aA k = 1) :
    XR W O rbBase B 120 (fun tr B' => tr = [] ∧ B'.a = B.a ∧ B'.e = B.e ∧
      (∀ x, x ≠ sY → x ≠ sU → x ≠ sX → x ≠ sQ → B'.v x = B.v x) ∧
      B'.v sY = if k ≠ r ∧ B.a aA k = 0 then 1 else 0) := by
  have hk' := sps_lt_of_win hwin
  have hr' := sps_lt_of_win hrw
  refine XR.mono (spi_wp_ok hW rbBase _ B ?_) (by decide) (fun tr B' h => ⟨h.1, h.2⟩)
  simp only [rbBase, candS, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e]
  simp (config := {decide := true}) only [if_true, if_false, hk, hr, hone]
  have hw2 : Win W (k : ℤ).toNat := by simpa using hwin
  simp only [Int.toNat_natCast, ChenCapacityTerminals.Exact.SPI.InR] at hw2 ⊢
  have hp : (0:ℤ) < 2 ^ (W - 1) := by positivity
  rcases hA with h | h <;> simp only [h] <;>
    refine ⟨⟨by omega, by omega⟩, fun h1 => ⟨by omega, hwin, ⟨by omega, by omega⟩, fun h2 => ⟨trivial, trivial,
      fun x a b c d => by simp [a, b, c, d], ?_⟩, fun h2 => ⟨trivial, trivial, fun x a b c d => by simp [a, b, c, d], ?_⟩⟩,
      fun h1 => ⟨⟨by omega, by omega⟩, fun h3 => ⟨by omega, hwin, ⟨by omega, by omega⟩, fun h2 => ⟨trivial, trivial,
      fun x a b c d => by simp [a, b, c, d], ?_⟩, fun h2 => ⟨trivial, trivial, fun x a b c d => by simp [a, b, c, d], ?_⟩⟩,
      fun h3 => ⟨trivial, trivial, fun x a b c d => by simp [a, b, c, d], ?_⟩⟩⟩ <;>
    first | omega | (split_ifs <;> omega) | (rw [if_pos ⟨by omega, trivial⟩])

def tfFlag : HS := seqs [.aget sX aTF sI, eqS sX sONE sT sD sU]

theorem sps_tfFlag (hW : 2 ≤ W) (k : ℕ) (B : ISt) (hk : B.v sI = k) (hwin : Win W k)
    (hone : B.v sONE = 1) (hT : ChenCapacityTerminals.Exact.SPI.InR W (B.a aTF k)) :
    XR W O tfFlag B 80 (fun tr B' => tr = [] ∧ B'.a = B.a ∧ B'.e = B.e ∧
      (∀ x, x ≠ sX → x ≠ sT → x ≠ sD → x ≠ sU → B'.v x = B.v x) ∧
      B'.v sT = if B.a aTF k = 1 then -1 else 0) := by
  refine XR.mono (c := 30 + (40 + 0)) ?_ (by norm_num) (fun tr B' h => h)
  unfold tfFlag
  refine XR.seqs_cons0 (spi_aget sX aTF sI B (by rw [hk]; positivity) (by rw [hk]; simpa using hwin))
    (fun B1 h1 => ?_)
  subst h1
  refine XR.seqs_cons (spi_eqS (by omega) sX sONE sT sD sU (by decide) (by decide) (by decide) _ ?_ ?_)
    (fun tr1 B2 h2 => ?_)
  · simpa [hk] using hT
  · simpa only [ISt.setv_v, if_neg (show sONE ≠ sX by decide), hone] using sps_InR_one hW
  · obtain ⟨rfl, q1, q2, q3, q4⟩ := h2
    refine XR.skip' ⟨by simp, q3, q4, fun x a b c d => ?_, ?_⟩
    · rw [q2 x b c d]; simp [a]
    · rw [q1]; simp only [ISt.setv_v, if_neg (show sONE ≠ sX by decide), if_true, hone, hk,
        Int.toNat_natCast]

def convB : HS := .seq tfFlag (seqs [.setc sY 0, .ite sT (.setc sY 1) .skip, .aset aA sI sY])

def convSc : List (Fin NV) := [sX, sT, sD, sU, sY]

theorem sps_convB (hW : 2 ≤ W) (k : ℕ) (B : ISt) (hk : B.v sI = k) (hwin : Win W k)
    (hone : B.v sONE = 1) (hT : ChenCapacityTerminals.Exact.SPI.InR W (B.a aTF k)) (cnt : Fin NV) (hcnt : cnt ∉ convSc) :
    XR W O convB B 200 (fun tr B' => tr = [] ∧ B'.e = B.e ∧ (∀ s, s ≠ aA → B'.a s = B.a s) ∧
      (∀ j, B'.a aA j = if j = k then (if B.a aTF k = 1 then 1 else 0) else B.a aA j) ∧
      B'.v cnt = B.v cnt + 0 ∧ ∀ x, x ∉ convSc → x ≠ cnt → B'.v x = B.v x) := by
  refine XR.mono (XR.seq0 (c2 := wcostI (seqs [.setc sY 0, .ite sT (.setc sY 1) .skip, .aset aA sI sY]))
    (sps_tfFlag (O := O) hW k B hk hwin hone hT) (fun B1 h1 => ?_)) (by decide) (fun tr B' h => h)
  obtain ⟨a1, e1, f1, t1⟩ := h1
  have hk1 : B1.v sI = k := by rw [f1 sI (by decide) (by decide) (by decide) (by decide), hk]
  refine XR.mono (spi_wp_ok (by omega) _ _ B1 ?_) le_rfl (fun tr B' h => ⟨h.1, h.2⟩)
  simp only [seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e, ISt.seta_a, ISt.seta_e, ISt.seta_v]
  simp (config := {decide := true}) only [if_true, if_false, hk1, t1, Int.toNat_natCast]
  have hw2 : Win W k := hwin
  simp only [convSc, List.mem_cons, List.not_mem_nil, or_false, not_or] at hcnt
  by_cases hT1 : B.a aTF k = 1
  · simp only [hT1, if_true]
    refine ⟨spi_InR_neg_one, fun _ => ⟨by positivity, hw2, e1, ?_, ?_, ?_, ?_⟩, fun h => absurd (by norm_num) h⟩
    · intro s hs; funext l; simp [hs, a1]
    · intro j; simp [a1]
    · simp [hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2.1, hcnt.2.2.2.2, f1 cnt hcnt.1 hcnt.2.1 hcnt.2.2.1 hcnt.2.2.2.1]
    · intro x hx hxc
      simp only [convSc, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, f1 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1]
  · simp only [hT1, if_false]
    refine ⟨spi_InR_zero, fun h => absurd h (by norm_num), fun _ => ⟨by positivity, hw2, e1, ?_, ?_, ?_, ?_⟩⟩
    · intro s hs; funext l; simp [hs, a1]
    · intro j; simp [a1]
    · simp [hcnt.1, hcnt.2.1, hcnt.2.2.1, hcnt.2.2.2.1, hcnt.2.2.2.2, f1 cnt hcnt.1 hcnt.2.1 hcnt.2.2.1 hcnt.2.2.2.1]
    · intro x hx hxc
      simp only [convSc, List.mem_cons, List.not_mem_nil, or_false, not_or] at hx
      simp [hx.1, hx.2.1, hx.2.2.1, hx.2.2.2.1, hx.2.2.2.2, f1 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1]

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def scanSc : List (Fin NV) := [sX, sT, sD, sU, sY, sQ]

theorem sps_not_mem_scanSc {x : Fin NV} (h : x ∉ scanSc) :
    x ≠ sX ∧ x ≠ sT ∧ x ≠ sD ∧ x ≠ sU ∧ x ≠ sY ∧ x ≠ sQ := by
  simp only [scanSc, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  exact h

def scan0 (wj : Bool) : HS :=
  seqs [rbBase, .aset aJ sI (if wj then sY else sZ), .add sCNT sCNT sY]

theorem sps_scan0 (hW : 2 ≤ W) (wj : Bool) (k r : ℕ) (B : ISt) (hk : B.v sI = k) (hwin : Win W k)
    (hr : B.v gR = r) (hrw : Win W r) (hone : B.v sONE = 1)
    (hA : B.a aA k = 0 ∨ B.a aA k = 1) (hZ : B.v sZ = 0) :
    XR W O (scan0 wj) B 200 (fun tr B' => tr = [] ∧ B'.e = B.e ∧ (∀ s, s ≠ aJ → B'.a s = B.a s) ∧
      (∀ j, B'.a aJ j = if j = k then
        (if wj then (if k ≠ r ∧ B.a aA k = 0 then 1 else 0) else 0) else B.a aJ j) ∧
      B'.v sCNT = B.v sCNT + (if k ≠ r ∧ B.a aA k = 0 then 1 else 0) ∧
      ∀ x, x ∉ scanSc → x ≠ sCNT → B'.v x = B.v x) := by
  refine XR.mono (XR.seqs_cons0 (c2 := wcostI (seqs [.aset aJ sI (if wj then sY else sZ),
    .add sCNT sCNT sY])) (sps_rbBase (O := O) (by omega) k r B hk hwin hr hrw hone hA)
    (fun B1 h1 => ?_)) (by cases wj <;> decide) (fun tr B' h => h)
  obtain ⟨a1, e1, f1, y1⟩ := h1
  have hk1 : B1.v sI = k := by rw [f1 sI (by decide) (by decide) (by decide) (by decide), hk]
  have hc1 : B1.v sCNT = B.v sCNT := f1 sCNT (by decide) (by decide) (by decide) (by decide)
  have hz1 : B1.v sZ = 0 := by rw [f1 sZ (by decide) (by decide) (by decide) (by decide), hZ]
  refine XR.mono (spi_wp_ok (by omega) _ _ B1 ?_) le_rfl (fun tr B' h => ⟨h.1, h.2⟩)
  cases wj <;>
  · simp only [seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e, ISt.seta_a, ISt.seta_e, ISt.seta_v,
      if_true, if_false, Bool.false_eq_true]
    simp (config := {decide := true}) only [if_true, if_false, hk1, y1, hz1, hc1, Int.toNat_natCast]
    refine ⟨by positivity, hwin, e1, fun s hs => ?_, fun j => ?_, ?_, fun x hx hxc => ?_⟩
    · funext l; simp [hs, a1]
    · simp [a1]
    · simp
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := sps_not_mem_scanSc hx
      simp [hxc, f1 x q5 q4 q1 q6]

def scan1 : HS :=
  .seq tfFlag (seqs [rbBase, .ite sT .skip (.setc sY 0), .aset aJ sI sY, .add sCNT sCNT sY])

theorem sps_scan1 (hW : 2 ≤ W) (k r : ℕ) (B : ISt) (hk : B.v sI = k) (hwin : Win W k)
    (hr : B.v gR = r) (hrw : Win W r) (hone : B.v sONE = 1)
    (hA : B.a aA k = 0 ∨ B.a aA k = 1) (hT : ChenCapacityTerminals.Exact.SPI.InR W (B.a aTF k)) :
    XR W O scan1 B 400 (fun tr B' => tr = [] ∧ B'.e = B.e ∧ (∀ s, s ≠ aJ → B'.a s = B.a s) ∧
      (∀ j, B'.a aJ j = if j = k then
        (if k ≠ r ∧ B.a aA k = 0 ∧ B.a aTF k = 1 then 1 else 0) else B.a aJ j) ∧
      B'.v sCNT = B.v sCNT + (if k ≠ r ∧ B.a aA k = 0 ∧ B.a aTF k = 1 then 1 else 0) ∧
      ∀ x, x ∉ scanSc → x ≠ sCNT → B'.v x = B.v x) := by
  refine XR.mono (XR.seq0
    (c2 := 120 + wcostI (seqs [.ite sT .skip (.setc sY 0), .aset aJ sI sY, .add sCNT sCNT sY]))
    (sps_tfFlag (O := O) hW k B hk hwin hone hT) (fun B1 h1 => ?_)) (by decide) (fun tr B' h => h)
  obtain ⟨a1, e1, f1, t1⟩ := h1
  have hk1 : B1.v sI = k := by rw [f1 sI (by decide) (by decide) (by decide) (by decide), hk]
  have hr1 : B1.v gR = r := by rw [f1 gR (by decide) (by decide) (by decide) (by decide), hr]
  have ho1 : B1.v sONE = 1 := by rw [f1 sONE (by decide) (by decide) (by decide) (by decide), hone]
  have hA1 : B1.a aA k = 0 ∨ B1.a aA k = 1 := by rw [a1]; exact hA
  refine XR.seqs_cons0 (sps_rbBase (O := O) (by omega) k r B1 hk1 hwin hr1 hrw ho1 hA1)
    (fun B2 h2 => ?_)
  obtain ⟨a2, e2, f2, y2⟩ := h2
  have hk2 : B2.v sI = k := by rw [f2 sI (by decide) (by decide) (by decide) (by decide), hk1]
  have hc2 : B2.v sCNT = B.v sCNT := by
    rw [f2 sCNT (by decide) (by decide) (by decide) (by decide),
      f1 sCNT (by decide) (by decide) (by decide) (by decide)]
  have ht2 : B2.v sT = if B.a aTF k = 1 then -1 else 0 := by
    rw [f2 sT (by decide) (by decide) (by decide) (by decide), t1]
  refine XR.mono (spi_wp_ok (by omega) _ _ B2 ?_) le_rfl (fun tr B' h => ⟨h.1, h.2⟩)
  simp only [seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e, ISt.seta_a, ISt.seta_e, ISt.seta_v]
  simp (config := {decide := true}) only [if_true, if_false, hk2, y2, hc2, ht2, Int.toNat_natCast,
    a1]
  by_cases hT1 : B.a aTF k = 1
  · simp only [hT1, if_true, and_true]
    refine ⟨spi_InR_neg_one, fun _ => ⟨by positivity, hwin, by rw [e2, e1], fun s hs => ?_, fun j => ?_,
      by simp, fun x hx hxc => ?_⟩, fun h => absurd (by norm_num) h⟩
    · funext l; simp [hs, a2, a1]
    · simp [a2, a1]
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := sps_not_mem_scanSc hx
      simp [hxc, q5, f2 x q5 q4 q1 q6, f1 x q1 q2 q3 q4]
  · simp only [hT1, if_false, and_false]
    refine ⟨spi_InR_zero, fun h => absurd h (by norm_num), fun _ => ⟨by positivity, hwin, by rw [e2, e1],
      fun s hs => ?_, fun j => ?_, by simp, fun x hx hxc => ?_⟩⟩
    · funext l; simp [hs, a2, a1]
    · simp [a2, a1]
    · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := sps_not_mem_scanSc hx
      simp [hxc, q5, f2 x q5 q4 q1 q6, f1 x q1 q2 q3 q4]

def unionB : HS := seqs [.aget sX aA sI, .aget sY aJ sI, .add sX sX sY, .aset aA sI sX]

theorem sps_unionB (hW : 2 ≤ W) (k : ℕ) (B : ISt) (hk : B.v sI = k) (hwin : Win W k) :
    XR W O unionB B 200 (fun tr B' => tr = [] ∧ B'.e = B.e ∧ (∀ s, s ≠ aA → B'.a s = B.a s) ∧
      (∀ j, B'.a aA j = if j = k then B.a aA k + B.a aJ k else B.a aA j) ∧
      B'.v sCNT = B.v sCNT + 0 ∧ ∀ x, x ∉ scanSc → x ≠ sCNT → B'.v x = B.v x) := by
  refine XR.mono (spi_wp_ok (by omega) _ _ B ?_) (by decide) (fun tr B' h => ⟨h.1, h.2⟩)
  simp only [unionB, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e, ISt.seta_a, ISt.seta_e,
    ISt.seta_v]
  simp (config := {decide := true}) only [if_true, if_false, hk, Int.toNat_natCast]
  refine ⟨by positivity, hwin, by positivity, hwin, by positivity, hwin, by simp, fun s hs => ?_,
    fun j => ?_, by simp, fun x hx hxc => ?_⟩
  · funext l; simp [hs]
  · simp
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := sps_not_mem_scanSc hx
    simp [q1, q5]

def halfB : HS := seqs [.add sU sI sONE, .add sU sU sU, .sub sT gD sU, .ite sT .skip (.add sCNT sCNT sONE)]

theorem sps_halfB (hW : 2 ≤ W) (k d : ℕ) (B : ISt) (hk : B.v sI = k) (hkd : k < d)
    (hd : B.v gD = d) (hwin : Win W d) (hone : B.v sONE = 1) :
    XR W O halfB B 100 (fun tr B' => tr = [] ∧ B'.e = B.e ∧ B'.a = B.a ∧
      B'.v sCNT = B.v sCNT + (if 2 * (k + 1) ≤ d then 1 else 0) ∧
      ∀ x, x ∉ scanSc → x ≠ sCNT → B'.v x = B.v x) := by
  have hd' := sps_lt_of_win hwin
  have hp : (0:ℤ) < 2 ^ (W - 1) := by positivity
  refine XR.mono (spi_wp_ok (by omega) _ _ B ?_) (by decide) (fun tr B' h => ⟨h.1, h.2⟩)
  simp only [halfB, seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e]
  simp (config := {decide := true}) only [if_true, if_false, hk, hd, hone]
  unfold ChenCapacityTerminals.Exact.SPI.InR
  refine ⟨⟨by omega, by omega⟩, fun h => ⟨by simp, by simp, ?_, fun x hx hxc => ?_⟩,
    fun h => ⟨by simp, by simp, ?_, fun x hx hxc => ?_⟩⟩
  · rw [if_neg (by omega)] <;> simp
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := sps_not_mem_scanSc hx
    simp [q2, q4]
  · rw [if_pos (by omega)] <;> simp
  · obtain ⟨q1, q2, q3, q4, q5, q6⟩ := sps_not_mem_scanSc hx
    simp [q2, q4, hxc]

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem sps_win_N {n : ℕ} (h : Win W n) : (n : ℤ) ≤ 2 ^ (W - 1) := (sps_lt_of_win h).le

theorem sps_bits01 {A : ISt} {t : Fin NA} {n : ℕ} {S : Finset ℕ} (h : BitsAt A t n S) (k : ℕ)
    (hk : k < n) : A.a t k = 0 ∨ A.a t k = 1 := by
  rw [h k hk]; split_ifs <;> simp

theorem sps_bits_zero {A : ISt} {t : Fin NA} {n : ℕ} {S : Finset ℕ} (h : BitsAt A t n S) (k : ℕ)
    (hk : k < n) : A.a t k = 0 ↔ k ∉ S := by
  rw [h k hk]; split_ifs with h1 <;> simp [h1]

def SFr (A B : ISt) (sc : List (Fin NV)) : Prop :=
  ∀ x, x ∉ sc → x ≠ sCNT → x ≠ sI → x ≠ sC → B.v x = A.v x

theorem sps_L_conv (hW : 2 ≤ W) (n : ℕ) (Tset : Finset ℕ) (A : ISt) (hn : A.v gN = n)
    (hwin : Win W n) (hone : A.v sONE = 1) (hT : ∀ k < n, ChenCapacityTerminals.Exact.SPI.InR W (A.a aTF k))
    (hmem : ∀ k < n, (A.a aTF k = 1 ↔ k ∈ Tset)) :
    XR W O (hfor sI sC gN sONE convB) A (n * 207 + 10) (fun tr B => tr = [] ∧ B.e = A.e ∧
      (∀ s, s ≠ aA → B.a s = A.a s) ∧ BitsAt B aA n Tset ∧ (∀ j, n ≤ j → B.a aA j = A.a aA j) ∧
      B.v sCNT = A.v sCNT ∧ SFr A B convSc) := by
  have H := sps_scan (O := O) (by omega) gN sCNT convSc aA (fun k => if A.a aTF k = 1 then 1 else 0)
    (fun _ => 0) convB n (sps_win_N hwin) 200 A (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn hone ?_
  · refine XR.mono H (by omega) ?_
    rintro tr B ⟨rfl, h2, h3, h4, h5, h6⟩
    refine ⟨rfl, h2, h3, fun v hv => ?_, fun j hj => ?_, by simp [h5], h6⟩
    · rw [h4 v, if_pos hv]; beta_reduce
      by_cases hm : A.a aTF v = 1
      · rw [if_pos hm, if_pos ((hmem v hv).1 hm)]
      · rw [if_neg hm, if_neg (fun h => hm ((hmem v hv).2 h))]
    · rw [h4 j, if_neg (by omega)]
  · intro k hk B hB hi ho
    obtain ⟨-, -, h3, -, -, -⟩ := hB
    have hTB : B.a aTF k = A.a aTF k := by rw [h3 aTF (by decide)]
    refine XR.mono (sps_convB (O := O) hW k B hi (sps_win_mono hwin hk.le) ho (by rw [hTB]; exact hT k hk)
      sCNT (by decide)) le_rfl ?_
    rintro tr B' ⟨q1, q2, q3, q4, q5, q6⟩
    exact ⟨q1, q2, q3, fun j => by rw [q4 j, hTB], q5, q6⟩

theorem sps_regionS_card (n r : ℕ) (S : Finset ℕ) (A : ISt) (hS : BitsAt A aA n S) :
    (∑ j ∈ Finset.range n, (if j ≠ r ∧ A.a aA j = 0 then (1 : ℤ) else 0)) = (regionS n r S).card := by
  rw [Finset.sum_congr rfl (g := fun j => if j ≠ r ∧ j ∉ S then (1 : ℤ) else 0)]
  · rw [Finset.sum_boole]; rfl
  · intro j hj
    simp only [sps_bits_zero hS j (Finset.mem_range.1 hj)]

theorem sps_L_scan0 (hW : 2 ≤ W) (wj : Bool) (n r : ℕ) (S : Finset ℕ) (A : ISt) (hn : A.v gN = n)
    (hwin : Win W n) (hrn : r < n) (hr : A.v gR = r) (hone : A.v sONE = 1) (hZ : A.v sZ = 0)
    (hS : BitsAt A aA n S) :
    XR W O (hfor sI sC gN sONE (scan0 wj)) A (n * 207 + 10) (fun tr B => tr = [] ∧ B.e = A.e ∧
      (∀ s, s ≠ aJ → B.a s = A.a s) ∧ BitsAt B aJ n (if wj then regionS n r S else ∅) ∧
      B.v sCNT = A.v sCNT + (regionS n r S).card ∧ SFr A B scanSc) := by
  have H := sps_scan (O := O) (by omega) gN sCNT scanSc aJ
    (fun k => if wj then (if k ≠ r ∧ A.a aA k = 0 then 1 else 0) else 0)
    (fun k => if k ≠ r ∧ A.a aA k = 0 then 1 else 0) (scan0 wj) n (sps_win_N hwin) 200 A
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn hone ?_
  · refine XR.mono H (by omega) ?_
    rintro tr B ⟨rfl, h2, h3, h4, h5, h6⟩
    refine ⟨rfl, h2, h3, fun v hv => ?_, by rw [h5, sps_regionS_card n r S A hS], h6⟩
    rw [h4 v, if_pos hv]; beta_reduce
    have hz := sps_bits_zero hS v hv
    cases wj <;> simp [regionS, hv, hz]
  · intro k hk B hB hi ho
    obtain ⟨-, -, h3, -, -, h6⟩ := hB
    have hAB : B.a aA k = A.a aA k := by rw [h3 aA (by decide)]
    have hrB : B.v gR = r := by rw [h6 gR (by decide) (by decide) (by decide) (by decide), hr]
    have hZB : B.v sZ = 0 := by rw [h6 sZ (by decide) (by decide) (by decide) (by decide), hZ]
    refine XR.mono (sps_scan0 (O := O) hW wj k r B hi (sps_win_mono hwin hk.le) hrB
      (sps_win_mono hwin hrn.le) ho (by rw [hAB]; exact sps_bits01 hS k hk) hZB) le_rfl ?_
    rintro tr B' ⟨q1, q2, q3, q4, q5, q6⟩
    exact ⟨q1, q2, q3, fun j => by rw [q4 j, hAB], by rw [q5, hAB], q6⟩

theorem sps_L_scan1 (hW : 2 ≤ W) (n r : ℕ) (S Tset : Finset ℕ) (A : ISt) (hn : A.v gN = n)
    (hwin : Win W n) (hrn : r < n) (hr : A.v gR = r) (hone : A.v sONE = 1)
    (hS : BitsAt A aA n S) (hT : ∀ k < n, ChenCapacityTerminals.Exact.SPI.InR W (A.a aTF k))
    (hmem : ∀ k < n, (A.a aTF k = 1 ↔ k ∈ Tset)) :
    XR W O (hfor sI sC gN sONE scan1) A (n * 407 + 10) (fun tr B => tr = [] ∧ B.e = A.e ∧
      (∀ s, s ≠ aJ → B.a s = A.a s) ∧ BitsAt B aJ n (Tset ∩ regionS n r S) ∧
      B.v sCNT = A.v sCNT + (Tset ∩ regionS n r S).card ∧ SFr A B scanSc) := by
  have H := sps_scan (O := O) (by omega) gN sCNT scanSc aJ
    (fun k => if k ≠ r ∧ A.a aA k = 0 ∧ A.a aTF k = 1 then 1 else 0)
    (fun k => if k ≠ r ∧ A.a aA k = 0 ∧ A.a aTF k = 1 then 1 else 0) scan1 n (sps_win_N hwin) 400 A
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn hone ?_
  · have hpt : ∀ v < n, ((v ≠ r ∧ A.a aA v = 0 ∧ A.a aTF v = 1) ↔ v ∈ Tset ∩ regionS n r S) := by
      intro v hv
      rw [sps_bits_zero hS v hv, hmem v hv]
      simp [regionS, hv]; tauto
    refine XR.mono H (by omega) ?_
    rintro tr B ⟨rfl, h2, h3, h4, h5, h6⟩
    refine ⟨rfl, h2, h3, fun v hv => ?_, ?_, h6⟩
    · rw [h4 v, if_pos hv]; beta_reduce
      by_cases hp : v ≠ r ∧ A.a aA v = 0 ∧ A.a aTF v = 1
      · rw [if_pos hp, if_pos ((hpt v hv).1 hp)]
      · rw [if_neg hp, if_neg (fun h => hp ((hpt v hv).2 h))]
    · rw [h5, Finset.sum_congr rfl (g := fun j => if j ∈ Tset ∩ regionS n r S then (1 : ℤ) else 0)]
      · have hsub : Finset.range n ∩ (Tset ∩ regionS n r S) = Tset ∩ regionS n r S := by
          ext v; simp only [Finset.mem_inter, Finset.mem_range, regionS, Finset.mem_filter]; tauto
        rw [Finset.sum_boole, Finset.filter_mem_eq_inter, hsub]
      · intro j hj
        have hj' := Finset.mem_range.1 hj
        beta_reduce
        by_cases hp : j ≠ r ∧ A.a aA j = 0 ∧ A.a aTF j = 1
        · rw [if_pos hp, if_pos ((hpt j hj').1 hp)]
        · rw [if_neg hp, if_neg (fun h => hp ((hpt j hj').2 h))]
  · intro k hk B hB hi ho
    obtain ⟨-, -, h3, -, -, h6⟩ := hB
    have hAB : B.a aA k = A.a aA k := by rw [h3 aA (by decide)]
    have hTB : B.a aTF k = A.a aTF k := by rw [h3 aTF (by decide)]
    have hrB : B.v gR = r := by rw [h6 gR (by decide) (by decide) (by decide) (by decide), hr]
    refine XR.mono (sps_scan1 (O := O) hW k r B hi (sps_win_mono hwin hk.le) hrB
      (sps_win_mono hwin hrn.le) ho (by rw [hAB]; exact sps_bits01 hS k hk)
      (by rw [hTB]; exact hT k hk)) le_rfl ?_
    rintro tr B' ⟨q1, q2, q3, q4, q5, q6⟩
    exact ⟨q1, q2, q3, fun j => by rw [q4 j, hAB, hTB], by rw [q5, hAB, hTB], q6⟩

theorem sps_L_union (hW : 2 ≤ W) (n r : ℕ) (S J : Finset ℕ) (A : ISt) (hn : A.v gN = n)
    (hwin : Win W n) (hone : A.v sONE = 1) (hS : BitsAt A aA n S) (hJ : BitsAt A aJ n J)
    (hJS : J ⊆ regionS n r S) :
    XR W O (hfor sI sC gN sONE unionB) A (n * 207 + 10) (fun tr B => tr = [] ∧ B.e = A.e ∧
      (∀ s, s ≠ aA → B.a s = A.a s) ∧ BitsAt B aA n (S ∪ J) ∧ (∀ j, n ≤ j → B.a aA j = A.a aA j) ∧
      B.v sCNT = A.v sCNT ∧ SFr A B scanSc) := by
  have H := sps_scan (O := O) (by omega) gN sCNT scanSc aA (fun k => A.a aA k + A.a aJ k)
    (fun _ => 0) unionB n (sps_win_N hwin) 200 A
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hn hone ?_
  · refine XR.mono H (by omega) ?_
    rintro tr B ⟨rfl, h2, h3, h4, h5, h6⟩
    refine ⟨rfl, h2, h3, fun v hv => ?_, fun j hj => by rw [h4 j, if_neg (by omega)], by simp [h5], h6⟩
    rw [h4 v, if_pos hv]; beta_reduce; rw [hS v hv, hJ v hv]
    by_cases hvJ : v ∈ J
    · have : v ∉ S := by
        have := hJS hvJ; simp only [regionS, Finset.mem_filter] at this; exact this.2.2
      simp [hvJ, this]
    · by_cases hvS : v ∈ S <;> simp [hvJ, hvS]
  · intro k hk B hB hi ho
    obtain ⟨-, -, h3, h4, -, -⟩ := hB
    have hAB : B.a aA k = A.a aA k := by rw [h4 k, if_neg (by omega)]
    have hJB : B.a aJ k = A.a aJ k := by rw [h3 aJ (by decide)]
    refine XR.mono (sps_unionB (O := O) hW k B hi (sps_win_mono hwin hk.le)) le_rfl ?_
    rintro tr B' ⟨q1, q2, q3, q4, q5, q6⟩
    exact ⟨q1, q2, q3, fun j => by rw [q4 j, hAB, hJB], q5, q6⟩

theorem sps_half_sum (d : ℕ) :
    (∑ k ∈ Finset.range d, (if 2 * (k + 1) ≤ d then (1 : ℤ) else 0)) = (d / 2 : ℕ) := by
  rw [Finset.sum_boole]
  have : (Finset.range d).filter (fun k => 2 * (k + 1) ≤ d) = Finset.range (d / 2) := by
    ext k; simp only [Finset.mem_filter, Finset.mem_range]; omega
  rw [this, Finset.card_range]

theorem sps_L_half (hW : 2 ≤ W) (d : ℕ) (A : ISt) (hd : A.v gD = d) (hwin : Win W d)
    (hone : A.v sONE = 1) :
    XR W O (hfor sI sC gD sONE halfB) A (d * 107 + 10) (fun tr B => tr = [] ∧ B.e = A.e ∧
      B.a = A.a ∧ B.v sCNT = A.v sCNT + (d / 2 : ℕ) ∧ SFr A B scanSc) := by
  have H := sps_scan (O := O) (by omega) gD sCNT scanSc aJ (fun k => A.a aJ k)
    (fun k => if 2 * (k + 1) ≤ d then 1 else 0) halfB d (sps_win_N hwin) 100 A
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) hd hone ?_
  · refine XR.mono H (by omega) ?_
    rintro tr B ⟨rfl, h2, h3, h4, h5, h6⟩
    refine ⟨rfl, h2, ?_, by rw [h5, sps_half_sum], h6⟩
    funext s l
    by_cases hs : s = aJ
    · subst hs; rw [h4 l]; split_ifs <;> rfl
    · rw [h3 s hs]
  · intro k hk B hB hi ho
    obtain ⟨-, -, h3, h4, -, h6⟩ := hB
    have hdB : B.v gD = d := by rw [h6 gD (by decide) (by decide) (by decide) (by decide), hd]
    refine XR.mono (sps_halfB (O := O) hW k d B hi hk hdB hwin ho) le_rfl ?_
    rintro tr B' ⟨q1, q2, q3, q4, q5⟩
    refine ⟨q1, q2, fun s _ => by rw [q3], fun j => ?_, q4, q5⟩
    rw [q3]
    by_cases hj : j = k
    · subst hj; rw [if_pos rfl, h4 j, if_neg (by omega)]
    · rw [if_neg hj]

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def KeepX (A A' : ISt) : Prop :=
  fpOf A ≤ fpOf A' ∧
  (∀ t : Fin NA, t = aPT ∨ t = aPH ∨ t = aPC ∨ t = aMA → A'.a t = A.a t) ∧
  (∀ s < 6, A'.a aG s = A.a aG s) ∧
  A'.v gN = A.v gN ∧ A'.v gR = A.v gR ∧ A'.v gL = A.v gL ∧
  A'.a 2 = A.a 2 ∧ A'.a 10 = A.a 10

theorem sps_KeepX_of_Keep {A A' : ISt} (h : ChenCapacityTerminals.Exact.SPI.Keep A A') : KeepX A A' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2⟩

theorem sps_KeepX_trans {A B C : ISt} (h1 : KeepX A B) (h2 : KeepX B C) : KeepX A C := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h2
  exact ⟨le_trans a1 b1, fun t ht => by rw [b2 t ht, a2 t ht], fun s hs => by rw [b3 s hs, a3 s hs],
    by rw [b4, a4], by rw [b5, a5], by rw [b6, a6], by rw [b7, a7], by rw [b8, a8]⟩

theorem sps_KeepX_refl (A : ISt) : KeepX A A :=
  ⟨le_rfl, fun _ _ => rfl, fun _ _ => rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem sps_Keep_of_KeepX {A A' : ISt} (h : KeepX A A') (hd : A'.v gD = A.v gD) : ChenCapacityTerminals.Exact.SPI.Keep A A' :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, hd, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2⟩

theorem sps_DZ_of_KeepX {A A' : ISt} (h : KeepX A A') (hD : DZ A) : DZ A' := by
  refine ⟨fun i => ?_, fun i => ?_⟩
  · rw [h.2.2.2.2.2.2.1]; exact hD.1 i
  · rw [h.2.2.2.2.2.2.2]; exact hD.2 i

theorem sps_GpAt_of_KeepX {A A' : ISt} {G : IntegerInput} {r : ℕ} (h : GpAt A G r) (hk : KeepX A A') :
    GpAt A' G r :=
  sps_GpAt_keep h ⟨hk.2.2.2.1, hk.2.2.2.2.1⟩ hk.2.1 hk.2.2.1

def MyFr (A A' : ISt) : Prop :=
  A'.e = A.e ∧ (∀ t : Fin NA, t ≠ aA → t ≠ aJ → A'.a t = A.a t) ∧
  ∀ x : Fin NV, 56 ≤ x.val → x ≠ gD → A'.v x = A.v x

theorem sps_MyFr_refl (A : ISt) : MyFr A A := ⟨rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

theorem sps_MyFr_trans {A B C : ISt} (h1 : MyFr A B) (h2 : MyFr B C) : MyFr A C :=
  ⟨by rw [h2.1, h1.1], fun t a b => by rw [h2.2.1 t a b, h1.2.1 t a b],
    fun x a b => by rw [h2.2.2 x a b, h1.2.2 x a b]⟩

theorem sps_MyFr_fp {A A' : ISt} (h : MyFr A A') : fpOf A' = fpOf A := by
  unfold fpOf; rw [h.2.2 gFP (by decide) (by decide)]

theorem sps_MyFr_KeepX {A A' : ISt} (h : MyFr A A') : KeepX A A' := by
  refine ⟨(sps_MyFr_fp h).ge, fun t ht => ?_, fun s _ => ?_, h.2.2 gN (by decide) (by decide),
    h.2.2 gR (by decide) (by decide), h.2.2 gL (by decide) (by decide),
    h.2.1 2 (by decide) (by decide), h.2.1 10 (by decide) (by decide)⟩
  · rcases ht with rfl | rfl | rfl | rfl <;> exact h.2.1 _ (by decide) (by decide)
  · rw [h.2.1 aG (by decide) (by decide)]

theorem sps_MyFr_Fresh {A A' : ISt} (h : MyFr A A') (hF : Fresh A) : Fresh A' := by
  refine ⟨by rw [h.2.2 gFP (by decide) (by decide)]; exact hF.1, fun j hj => ?_⟩
  rw [sps_MyFr_fp h] at hj; rw [h.1]; exact hF.2 j hj

theorem sps_MyFr_IncAt {A A' : ISt} {c : ℕ × List ℕ} (h : MyFr A A') (hI : IncAt A c) : IncAt A' c :=
  sps_IncAt_keep hI (h.2.2 gBV (by decide) (by decide)) (h.2.2 gBP (by decide) (by decide))
    (h.2.2 gBL (by decide) (by decide)) (sps_MyFr_fp h).ge (fun j _ => by rw [h.1])

theorem sps_MyFr_GpAt {A A' : ISt} {G : IntegerInput} {r : ℕ} (h : MyFr A A') (hG : GpAt A G r) :
    GpAt A' G r := sps_GpAt_of_KeepX hG (sps_MyFr_KeepX h)

theorem sps_SFr_hi {A B : ISt} {sc : List (Fin NV)} (h : SFr A B sc) (hsc : ∀ y ∈ sc, y.val < 56)
    (x : Fin NV) (hx : 56 ≤ x.val) : B.v x = A.v x := by
  refine h x (fun hm => absurd (hsc x hm) (by omega)) ?_ ?_ ?_ <;>
    · intro he; subst he; revert hx; decide

theorem sps_scanSc_lo : ∀ y ∈ scanSc, y.val < 56 := by decide
theorem sps_convSc_lo : ∀ y ∈ convSc, y.val < 56 := by decide

def PhK (A A' : ISt) : Prop :=
  KeepX A A' ∧ Fresh A' ∧ (∀ j < fpOf A, A'.e j = A.e j) ∧
  A'.v gBV = A.v gBV ∧ A'.v gBP = A.v gBP ∧ A'.v gBL = A.v gBL

theorem sps_PhK_IncAt {A A' : ISt} {c : ℕ × List ℕ} (h : PhK A A') (hI : IncAt A c) : IncAt A' c :=
  sps_IncAt_keep hI h.2.2.2.1 h.2.2.2.2.1 h.2.2.2.2.2 h.1.1 h.2.2.1

theorem sps_PhK_trans {A B C : ISt} (h1 : PhK A B) (h2 : PhK B C) : PhK A C := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h1
  obtain ⟨b1, b2, b3, b4, b5, b6⟩ := h2
  exact ⟨sps_KeepX_trans a1 b1, b2, fun j hj => by rw [b3 j (lt_of_lt_of_le hj a1.1), a3 j hj],
    by rw [b4, a4], by rw [b5, a5], by rw [b6, a6]⟩

theorem sps_PhK_of_MyFr {A A' : ISt} (h : MyFr A A') (hF : Fresh A) : PhK A A' :=
  ⟨sps_MyFr_KeepX h, sps_MyFr_Fresh h hF, fun j _ => by rw [h.1],
    h.2.2 gBV (by decide) (by decide), h.2.2 gBP (by decide) (by decide),
    h.2.2 gBL (by decide) (by decide)⟩

theorem sps_ValB_W {W : ℕ} {G : IntegerInput} {FP : ℕ} (h : ValB W G FP) : 22 ≤ W := by
  unfold ValB at h
  by_contra hW
  have h1 : 2 ^ (W - 1) ≤ 2 ^ 20 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h2 : 2 ^ 20 ≤ 2 ^ 20 * (FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 := by
    have : 1 ≤ (FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 :=
      Nat.one_le_iff_ne_zero.2 (by positivity)
    calc 2 ^ 20 = 2 ^ 20 * 1 := by ring
      _ ≤ 2 ^ 20 * ((FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6) := by gcongr
      _ = _ := by ring
  omega

theorem sps_ValB_win {W : ℕ} {G : IntegerInput} {FP : ℕ} (h : ValB W G FP) (k : ℕ)
    (hk : k ≤ G.n + 1) : Win W k := by
  unfold ValB at h; unfold Win
  have h6 : 132 + 32 * k ≤ 2 ^ 20 * (FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 := by
    have a : G.n + 2 ≤ G.n + G.arcs.length + tcap G + 2 := by omega
    have b : (G.n + 2) ≤ (G.n + 2) ^ 6 := Nat.le_self_pow (by norm_num) _
    have c : (G.n + 2) ^ 6 ≤ (G.n + G.arcs.length + tcap G + 2) ^ 6 := Nat.pow_le_pow_left a 6
    have d : (G.n + G.arcs.length + tcap G + 2) ^ 6 ≤ (FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 :=
      Nat.le_mul_of_pos_left _ (by omega)
    have e : 2 ^ 20 * ((FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6) =
        2 ^ 20 * (FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 := by ring
    omega
  omega

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

structure SCtx (PT : List TrulySubcubicAPSP.Instr) (W : ℕ) (O : IntegerQuery → IntegerAnswer)
    (G : IntegerInput) (r i : ℕ) (T : ℕ → ℕ) : Prop where
  hv : G.Valid
  hr : r < G.n
  hO : LawfulWordOracle O
  hreach : reachSet G r = Finset.range G.n
  hi : i ≤ nScales (prepG G r)
  hT : Monotone T
  hW : 2 ≤ W
  hbb : ∀ d, 1 ≤ d → d ≤ G.n → ∃ ticks m, ticks ≤ T d ∧ BBRun PT W (prepG G r) r (2 ^ i) d ticks m
  hrT : ∀ d, 1 ≤ d → d ≤ G.n → r ∉ tfOf PT W (prepG G r) r (2 ^ i) d
  hprep : PrepOK G r (prepG G r)

def P1 : HS := seqs [.setc sONE 1, .setc sCNT 0, hfor sI sC gD sONE halfB, .sub sT sCNT sONE,
  .ite sT (.setc sCNT 1) .skip, .mov gD sCNT, .setc sV 1, .sub sV sV gD]

theorem sps_P1 (hW : 2 ≤ W) (d : ℕ) (B : ISt) (hd : B.v gD = d) (hwin : Win W d) :
    XR W O P1 B (d * 107 + 100) (fun tr B' => tr = [] ∧ MyFr B B' ∧ B'.a = B.a ∧
      B'.v gD = (max 1 (d / 2) : ℕ) ∧ B'.v sV = 1 - (max 1 (d / 2) : ℕ)) := by
  have hd' := sps_lt_of_win hwin
  have hp : (0:ℤ) < 2 ^ (W - 1) := by positivity
  refine XR.mono (c := cC 1 + (cC 0 + ((d * (100 + 7) + 10) + wcostI (seqs [.sub sT sCNT sONE,
    .ite sT (.setc sCNT 1) .skip, .mov gD sCNT, .setc sV 1, .sub sV sV gD])))) ?h ?hc (fun _ _ h => h)
  case h =>
    unfold P1
    refine XR.seqs_cons0 (spi_setc sONE 1 B) (fun B1 h1 => ?_); subst h1
    refine XR.seqs_cons0 (spi_setc sCNT 0 _) (fun B2 h2 => ?_); subst h2
    refine XR.seqs_cons0 (sps_L_half hW d _ (by simp only [ISt.setv_v, if_neg (show gD ≠ sCNT by decide),
      if_neg (show gD ≠ sONE by decide), hd]) hwin (by simp only [ISt.setv_v, if_neg (show sONE ≠ sCNT by decide), if_true]))
      (fun B3 h3 => ?_)
    obtain ⟨e3, a3, c3, f3⟩ := h3
    have hlo := sps_SFr_hi f3 sps_scanSc_lo
    have hd3 : B3.v gD = d := by
      rw [hlo gD (by decide)]; simp; rw [if_neg (by decide), if_neg (by decide), hd]
    have ho3 : B3.v sONE = 1 := by
      rw [f3 sONE (by decide) (by decide) (by decide) (by decide)]; simp; decide
    have hc3 : B3.v sCNT = (d / 2 : ℕ) := by rw [c3]; simp
    refine XR.mono (spi_wp_ok (by omega) _ _ B3 ?_) le_rfl (fun tr B' h => ⟨h.1, h.2⟩)
    simp only [seqs, wpI, ISt.setv_v, ISt.setv_a, ISt.setv_e]
    simp (config := {decide := true}) only [if_true, if_false, hd3, ho3, hc3]
    have hdd : ((d / 2 : ℕ) : ℤ) ≤ d := by exact_mod_cast Nat.div_le_self d 2
    unfold ChenCapacityTerminals.Exact.SPI.InR
    refine ⟨⟨by omega, by omega⟩, fun h => ⟨?_, by simp [a3], ?_, ?_⟩, fun h => ⟨?_, by simp [a3], ?_, ?_⟩⟩
    · refine ⟨by simp [e3], fun t _ _ => by simp [a3], fun x hx hxd => ?_⟩
      have : x ≠ sV := by intro h'; subst h'; revert hx; decide
      have : x ≠ sT := by intro h'; subst h'; revert hx; decide
      have : x ≠ sCNT := by intro h'; subst h'; revert hx; decide
      have : x ≠ sONE := by intro h'; subst h'; revert hx; decide
      simp [*, hlo x hx]
    · have : d / 2 = 0 := by omega
      simp [this]
    · have : d / 2 = 0 := by omega
      simp [this]
    · refine ⟨by simp [e3], fun t _ _ => by simp [a3], fun x hx hxd => ?_⟩
      have : x ≠ sV := by intro h'; subst h'; revert hx; decide
      have : x ≠ sT := by intro h'; subst h'; revert hx; decide
      have : x ≠ sCNT := by intro h'; subst h'; revert hx; decide
      have : x ≠ sONE := by intro h'; subst h'; revert hx; decide
      simp [*, hlo x hx]
    · have : 1 ≤ d / 2 := by omega
      simp [Nat.max_eq_right this]
    · have : 1 ≤ d / 2 := by omega
      simp [Nat.max_eq_right this]
  case hc => simp only [wcostI, seqs, HV.cC_0, HV.cC_1]; omega

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem sps_ws_le {wB wB' W X Y : ℕ} (h : (wB' * Y) ^ 4 < 2 ^ (W - 4)) (hw : wB ≤ wB') (hXY : X ≤ Y) :
    (wB * X) ^ 4 < 2 ^ (W - 4) :=
  lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.mul_le_mul hw hXY) 4) h

theorem sps_bbcall {PT : List TrulySubcubicAPSP.Instr} {bbp : HS} (h1 : BBPhaseSpec PT bbp)
    {G : IntegerInput} {r i : ℕ} {T : ℕ → ℕ} (ctx : SCtx PT W O G r i T) (d : ℕ) (B : ISt)
    (hGp : GpAt B G r) (hF : Fresh B) (hDZ : DZ B) (hL : B.v gL = 2 ^ i) (hd : B.v gD = d)
    (hd1 : 1 ≤ d) (hdn : d ≤ G.n) (hwB : h1.choose_spec.choose ≤ W)
    (hws : (h1.choose_spec.choose * (fpOf B + G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4))
    (hVB : ValB W G (fpOf B + h1.choose * (msz (prepG G r) + 8))) :
    XR W O bbp B (h1.choose * bbCost (T d) (msz (prepG G r))) (fun tr B' => tr = [] ∧ PhK B B' ∧
      ChenCapacityTerminals.Exact.SPI.Keep B B' ∧ fpOf B' ≤ fpOf B + h1.choose * (msz (prepG G r) + 8) ∧ B'.a aA = B.a aA ∧
      (∀ v < G.n, ChenCapacityTerminals.Exact.SPI.InR W (B'.a aTF v)) ∧
      ∀ v < G.n, (B'.a aTF v = 1 ↔ v ∈ tfOf PT W (prepG G r) r (2 ^ i) d)) := by
  obtain ⟨ticks, m, hticks, hrun⟩ := ctx.hbb d hd1 hdn
  have hb := h1.choose_spec.choose_spec W O G r (2 ^ i) d (T d) ticks m B ctx.hv ctx.hr hGp hF hDZ hL
    hd hd1 hdn hrun hticks hwB
    (sps_ws_le hws le_rfl (by have := ctx.hT hdn; omega)) hVB
  refine XR.mono hb le_rfl ?_
  rintro tr B' ⟨q1, q2, q3, q4, q5, q6, q7, q8, q9, q10⟩
  refine ⟨q1, ⟨sps_KeepX_of_Keep q2, q3, q5, q7, q8, q9⟩, q2, q4, q6, fun v hv => ?_, fun v hv => ?_⟩
  · rw [q10 v hv]; exact spi_InR_toInt _
  · rw [q10 v hv, sps_mem_tfOf ctx.hW hrun v hv]

theorem sps_MyFr_of_scan {B B' B2 : ISt} {sc : List (Fin NV)} (hsc : ∀ y ∈ sc, y.val < 56)
    (h1 : B'.e = B.e) (h2 : B'.a = B.a) (h3 : ∀ x : Fin NV, 56 ≤ x.val → B'.v x = B.v x)
    (he : B2.e = B'.e) (ha : ∀ s, s ≠ aA → s ≠ aJ → B2.a s = B'.a s) (hf : SFr B' B2 sc) :
    MyFr B B2 :=
  ⟨by rw [he, h1], fun t a b => by rw [ha t a b, h2],
    fun x hx _ => by rw [sps_SFr_hi hf hsc x hx, h3 x hx]⟩

def Jg (Tf : ℕ → Finset ℕ) (n r g : ℕ) (S : Finset ℕ) : Finset ℕ :=
  if 1 < g then Tf g ∩ regionS n r S else regionS n r S

def P2a (bbp : HS) : HS := seqs [bbp, .setc sONE 1, .setc sCNT 0, hfor sI sC gN sONE scan1]
def P2b : HS := seqs [.setc sONE 1, .setc sZ 0, .setc sCNT 0, hfor sI sC gN sONE (scan0 true)]
def P2 (bbp : HS) : HS := .ite sV (P2a bbp) P2b

theorem sps_P2 {PT : List TrulySubcubicAPSP.Instr} {bbp : HS} (h1 : BBPhaseSpec PT bbp)
    {G : IntegerInput} {r i : ℕ} {T : ℕ → ℕ} (ctx : SCtx PT W O G r i T) (g : ℕ) (S : Finset ℕ)
    (B : ISt) (hGp : GpAt B G r) (hF : Fresh B) (hDZ : DZ B) (hL : B.v gL = 2 ^ i)
    (hg : B.v gD = g) (hg1 : 1 ≤ g) (hgn : g ≤ G.n) (hV : B.v sV = 1 - g) (hS : BitsAt B aA G.n S)
    (hwB : h1.choose_spec.choose ≤ W)
    (hws : (h1.choose_spec.choose * (fpOf B + G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4))
    (hVB : ValB W G (fpOf B + h1.choose * (msz (prepG G r) + 8))) :
    XR W O (P2 bbp) B ((if 1 < g then h1.choose * bbCost (T g) (msz (prepG G r)) else 0) +
        G.n * 407 + 50) (fun tr B' => tr = [] ∧ PhK B B' ∧
      fpOf B' ≤ fpOf B + (if 1 < g then h1.choose * (msz (prepG G r) + 8) else 0) ∧
      B'.a aA = B.a aA ∧ B'.v gD = g ∧ DZ B' ∧
      BitsAt B' aJ G.n (Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r g S) ∧
      B'.v sCNT = (Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r g S).card) := by
  have hW := ctx.hW
  have hwin : Win W G.n := sps_ValB_win hVB G.n (by omega)
  have hrw : Win W r := sps_ValB_win hVB r (by have := ctx.hr; omega)
  have hn : B.v gN = G.n := hGp.hn
  have hr : B.v gR = r := hGp.hr
  have hgw : (g : ℤ) < 2 ^ (W - 1) := lt_of_le_of_lt (by exact_mod_cast hgn) (sps_lt_of_win hwin)
  have hVR : ChenCapacityTerminals.Exact.SPI.InR W (B.v sV) := by rw [hV]; unfold ChenCapacityTerminals.Exact.SPI.InR; constructor <;> omega
  refine XR.mono (XR.ite (by omega) hVR (ca := (if 1 < g then h1.choose * bbCost (T g) (msz (prepG G r)) else 0) +
      (cC 1 + (cC 0 + ((G.n * 407 + 10) + 0)))) (cb := cC 1 + (cC 0 + (cC 0 + ((G.n * 207 + 10) + 0))))
      (fun hlt => ?_) (fun hge => ?_)) ?_ (fun tr B' h => h)
  ·
    have hg2 : 1 < g := by rw [hV] at hlt; omega
    rw [if_pos hg2]
    unfold P2a
    refine XR.seqs_cons0 (sps_bbcall h1 ctx g B hGp hF hDZ hL hg hg1 hgn hwB
      (sps_ws_le hws le_rfl le_rfl) hVB) (fun B1 h1' => ?_)
    obtain ⟨k1, keep1, f1, a1, t1, m1⟩ := h1'
    refine XR.seqs_cons0 (spi_setc sONE 1 B1) (fun B2 h2 => ?_); subst h2
    refine XR.seqs_cons0 (spi_setc sCNT 0 _) (fun B3 h3 => ?_); subst h3
    have hS1 : BitsAt B1 aA G.n S := fun v hv => by rw [a1]; exact hS v hv
    refine XR.seqs_cons (sps_L_scan1 hW G.n r S (tfOf PT W (prepG G r) r (2 ^ i) g) _
      (by simp [hn, keep1.2.2.2.1]; rfl) hwin ctx.hr
      (by simp only [ISt.setv_v, if_neg (show gR ≠ sCNT by decide), if_neg (show gR ≠ sONE by decide)]
          rw [keep1.2.2.2.2.1, hr])
      (by simp only [ISt.setv_v, if_neg (show sONE ≠ sCNT by decide), if_true])
      (fun v hv => by simpa using hS1 v hv) (fun v hv => by simpa using t1 v hv)
      (fun v hv => by simpa using m1 v hv)) (fun tr4 B4 h4 => ?_)
    obtain ⟨rfl, e4, a4, b4, c4, f4⟩ := h4
    refine XR.skip' ⟨by simp, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have hmy : MyFr B1 B4 := sps_MyFr_of_scan sps_scanSc_lo (by simp) (by simp)
        (fun x hx => by
          have h1x : x ≠ sCNT := by intro h; subst h; revert hx; decide
          have h2x : x ≠ sONE := by intro h; subst h; revert hx; decide
          simp [h1x, h2x]) e4 (fun s _ hs => a4 s hs) f4
      exact sps_PhK_trans k1 (sps_PhK_of_MyFr hmy k1.2.1)
    · have hmy : fpOf B4 = fpOf B1 := by
        unfold fpOf; rw [sps_SFr_hi f4 sps_scanSc_lo gFP (by decide)]; simp; rfl
      rw [hmy, if_pos hg2]; exact f1
    · rw [a4 aA (by decide)]; simp [a1]
    · rw [sps_SFr_hi f4 sps_scanSc_lo gD (by decide)]; simp
      rw [if_neg (by decide), if_neg (by decide), keep1.2.2.2.2.2.2.1, hg]
    · refine sps_DZ_of_KeepX (A := B) ?_ hDZ
      refine sps_KeepX_trans (sps_KeepX_of_Keep keep1) (sps_MyFr_KeepX ?_)
      exact sps_MyFr_of_scan sps_scanSc_lo (by simp) (by simp)
        (fun x hx => by
          have h1x : x ≠ sCNT := by intro h; subst h; revert hx; decide
          have h2x : x ≠ sONE := by intro h; subst h; revert hx; decide
          simp [h1x, h2x]) e4 (fun s _ hs => a4 s hs) f4
    · unfold Jg; rw [if_pos hg2]; exact b4
    · unfold Jg; rw [if_pos hg2, c4]; simp
  ·
    have hg2 : ¬ 1 < g := by rw [hV] at hge; omega
    unfold P2b
    refine XR.seqs_cons0 (spi_setc sONE 1 B) (fun B2 h2 => ?_); subst h2
    refine XR.seqs_cons0 (spi_setc sZ 0 _) (fun B3 h3 => ?_); subst h3
    refine XR.seqs_cons0 (spi_setc sCNT 0 _) (fun B5 h5 => ?_); subst h5
    refine XR.seqs_cons (sps_L_scan0 hW true G.n r S _ (by simp [hn]; rfl) hwin ctx.hr
      (by simp only [ISt.setv_v, if_neg (show gR ≠ sCNT by decide), if_neg (show gR ≠ sONE by decide),
          if_neg (show gR ≠ sZ by decide)]; rw [hr])
      (by simp only [ISt.setv_v, if_neg (show sONE ≠ sCNT by decide), if_neg (show sONE ≠ sZ by decide),
          if_true])
      (by simp only [ISt.setv_v, if_neg (show sZ ≠ sCNT by decide), if_true])
      (fun v hv => by simpa using hS v hv)) (fun tr4 B4 h4 => ?_)
    obtain ⟨rfl, e4, a4, b4, c4, f4⟩ := h4
    have hmy : MyFr B B4 := sps_MyFr_of_scan sps_scanSc_lo (by simp) (by simp)
        (fun x hx => by
          have h1x : x ≠ sCNT := by intro h; subst h; revert hx; decide
          have h2x : x ≠ sONE := by intro h; subst h; revert hx; decide
          have h3x : x ≠ sZ := by intro h; subst h; revert hx; decide
          simp [h1x, h2x, h3x]) e4 (fun s _ hs => a4 s hs) f4
    refine XR.skip' ⟨by simp, sps_PhK_of_MyFr hmy hF, ?_, ?_, ?_,
      sps_DZ_of_KeepX (sps_MyFr_KeepX hmy) hDZ, ?_, ?_⟩
    · rw [sps_MyFr_fp hmy, if_neg hg2]; simp
    · rw [a4 aA (by decide)]; simp
    · rw [sps_SFr_hi f4 sps_scanSc_lo gD (by decide)]; simp
      rw [if_neg (by decide), if_neg (by decide), if_neg (by decide), hg]
    · unfold Jg; rw [if_neg hg2]; simpa using b4
    · unfold Jg; rw [if_neg hg2, c4]; simp
  · by_cases hg2 : 1 < g
    · rw [if_pos hg2]; simp only [HV.cC_0, HV.cC_1]; omega
    · rw [if_neg hg2]; simp only [HV.cC_0, HV.cC_1]; omega

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem sps_listOf_length (n : ℕ) (J : Finset ℕ) : (listOf n J).length ≤ n := by
  unfold listOf
  exact le_trans (List.length_filter_le _ _) (by simp)

theorem sps_listOf_nil (n : ℕ) (J : Finset ℕ) (hJ : J ⊆ Finset.range n) :
    listOf n J = [] ↔ J.card = 0 := by
  unfold listOf
  rw [List.filter_eq_nil_iff, Finset.card_eq_zero]
  constructor
  · intro h; ext x; simp only [Finset.notMem_empty, iff_false]; intro hx
    have := h x (List.mem_range.2 (Finset.mem_range.1 (hJ hx))); simp_all
  · rintro rfl x _; simp

theorem sps_nodeSz_child (nd : INode) (H : List ℕ) (S : Finset ℕ) :
    nodeSz (nd.child H S) ≤ 6 + 3 * nd.arcs.length + H.length + nd.k := by
  simp only [nodeSz, INode.child, List.length_map, List.length_append, List.length_singleton]
  have h1 := List.length_filter_le (fun e : IntegerArc => decide (e.head ∈ S ∧ e.head < nd.k)) nd.arcs
  have h2 := List.length_filter_le (fun t => decide (t ∈ S ∧ t < nd.k)) H
  have h3 := List.length_filter_le (fun x => decide (x ∈ S)) (List.range nd.k)
  simp only [List.length_range] at h3
  omega

theorem sps_nodeSz_bRoot (Gp : IntegerInput) (r : ℕ) (S : Finset ℕ) (Jl : List ℕ)
    (hJl : Jl.length ≤ Gp.n) : nodeSz (bRoot Gp r S Jl) ≤ 6 * (msz Gp + 1) := by
  have := sps_nodeSz_child (gNode Gp r) Jl (regionS Gp.n r S)
  have e1 : (gNode Gp r).arcs.length = Gp.arcs.length := rfl
  have e2 : (gNode Gp r).k = Gp.n := rfl
  rw [e1, e2] at this
  unfold bRoot msz
  omega

theorem sps_NodeAtI_e {A A' : ISt} {p : ℕ} {nd : INode} (h : NodeAtI A p nd) (he : A'.e = A.e) :
    NodeAtI A' p nd := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
  exact ⟨by rw [he]; exact h1, by rw [he]; exact h2, by rw [he]; exact h3, by rw [he]; exact h4,
    fun i hi => by rw [he]; exact h5 i hi, fun j hj => by rw [he]; exact h6 j hj,
    fun x hx => by rw [he]; exact h7 x hx⟩

theorem sps_le1 (a b m z : ℕ) : a + b * m ≤ a + (b + 6) * m + z := by nlinarith

theorem sps_le2 (a b m z ns : ℕ) (h : ns ≤ 6 * m) : a + ns + z ≤ a + (b + 6) * m + z := by nlinarith

theorem sps_seqs1 {s : HS} {A : ISt} {c : ℕ} {P : List IntegerQuery → ISt → Prop}
    (h : XR W O s A c P) : XR W O (seqs [s]) A (c + 0) P :=
  XR.seq h (fun tr A' p => XR.skip' (by simpa using p))

noncomputable def btOf (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r L : ℕ)
    (S J : Finset ℕ) : List IntegerQuery × List (ℕ × List ℕ) :=
  if listOf Gp.n J = [] then ([], []) else batchRes O Gp r S (listOf Gp.n J) L

noncomputable def btX (O : IntegerQuery → IntegerAnswer) (Gp : IntegerInput) (r L : ℕ)
    (S J : Finset ℕ) : ℕ :=
  flowVolume (btOf O Gp r L S J).1 + (btOf O Gp r L S J).1.length + msz Gp + 1

def P3 (rootb batch : HS) : HS := seqs [.setc sV 0, .sub sV sV sCNT,
  .ite sV (seqs [rootb, .setc sONE 1, hfor sI sC gN sONE unionB, batch]) .skip]

theorem sps_P3 {PT : List TrulySubcubicAPSP.Instr} {rootb batch : HS} (h3 : RootSpec rootb)
    (h5 : BatchSpec batch) (tS : TestSound) {G : IntegerInput} {r i : ℕ} {T : ℕ → ℕ}
    (ctx : SCtx PT W O G r i T) (d : ℕ) (S J : Finset ℕ) (c0 : ℕ × List ℕ) (B : ISt)
    (hGp : GpAt B G r) (hF : Fresh B) (hDZ : DZ B) (hL : B.v gL = 2 ^ i) (hI : IncAt B c0)
    (hc0 : c0.1 ≤ tcap G) (hS : BitsAt B aA G.n S) (hJ : BitsAt B aJ G.n J)
    (hJS : J ⊆ regionS G.n r S) (hcnt : B.v sCNT = J.card) (hd1 : 1 ≤ d)
    (hreg : regionS G.n r S ≠ ∅) (hpass : testPass O (prepG G r) r S d (2 ^ i))
    (hVB : ValB W G (fpOf B + (h3.choose + 6) * (msz (prepG G r) + 1) +
      h5.choose * btX O (prepG G r) r (2 ^ i) S J)) :
    XR W O (P3 rootb batch) B (h3.choose * (msz (prepG G r) + 1) + G.n * 207 + 50 +
        h5.choose * btX O (prepG G r) r (2 ^ i) S J) (fun tr B' =>
      tr = (btOf O (prepG G r) r (2 ^ i) S J).1 ∧ KeepX B B' ∧ Fresh B' ∧
      (∀ j < fpOf B, B'.e j = B.e j) ∧
      fpOf B' ≤ fpOf B + 6 * (msz (prepG G r) + 1) + h5.choose * btX O (prepG G r) r (2 ^ i) S J ∧
      IncAt B' (bestOf c0 (btOf O (prepG G r) r (2 ^ i) S J).2) ∧ B'.v gD = B.v gD ∧ DZ B' ∧
      BitsAt B' aA G.n (S ∪ J) ∧ (∀ j, G.n ≤ j → B'.a aA j = B.a aA j)) := by
  have hW := ctx.hW
  have hwin : Win W G.n := sps_ValB_win hVB G.n (by omega)
  have hJn : J ⊆ Finset.range G.n := fun x hx => by
    have := hJS hx; simp only [regionS, Finset.mem_filter] at this; exact this.1
  have hcardn : J.card ≤ G.n := by simpa using Finset.card_le_card hJn
  have hcw : (J.card : ℤ) < 2 ^ (W - 1) :=
    lt_of_le_of_lt (by exact_mod_cast hcardn) (sps_lt_of_win hwin)
  have hn : B.v gN = G.n := hGp.hn
  refine XR.mono (c := cC 0 + (1 + (max (if listOf G.n J = [] then 0 else
      h3.choose * (msz (prepG G r) + 1) + (cC 1 + ((G.n * (200 + 7) + 10) +
      (h5.choose * (flowVolume (batchRes O (prepG G r) r S (listOf G.n J) (2 ^ i)).1 +
        (batchRes O (prepG G r) r S (listOf G.n J) (2 ^ i)).1.length + msz (prepG G r) + 1) + 0))))
      0 + 5 + 0))) ?h ?hc (fun _ _ h => h)
  case hc =>
    unfold btX btOf
    simp only [show (prepG G r).n = G.n from rfl]
    by_cases hJe : listOf G.n J = []
    · simp only [if_pos hJe, HV.cC_0]; omega
    · simp only [if_neg hJe, HV.cC_0, HV.cC_1]; omega
  case h =>
  unfold P3
  refine XR.seqs_cons0 (spi_setc sV 0 B) (fun B1 h1 => ?_); subst h1
  refine XR.seqs_cons0 (spi_sub sV sV sCNT _) (fun B2 h2 => ?_); subst h2
  have hV2 : ((B.setv sV 0).setv sV ((B.setv sV 0).v sV - (B.setv sV 0).v sCNT)).v sV = -(J.card : ℤ) := by
    simp [hcnt, show sCNT ≠ sV by decide]
  refine sps_seqs1 (XR.ite (by omega) (by rw [hV2]; unfold ChenCapacityTerminals.Exact.SPI.InR; constructor <;> omega)
    (fun hlt => ?_) (fun hge => ?_))
  ·
    have hJne : listOf G.n J ≠ [] := by
      rw [hV2] at hlt; rw [Ne, sps_listOf_nil G.n J hJn]; omega
    rw [if_neg hJne]
    set B2 := (B.setv sV 0).setv sV ((B.setv sV 0).v sV - (B.setv sV 0).v sCNT) with hB2
    have hmy2 : MyFr B B2 := ⟨rfl, fun _ _ _ => rfl, fun x hx _ => by
      have : x ≠ sV := by intro h; subst h; revert hx; decide
      simp [hB2, this]⟩
    have hGp2 := sps_MyFr_GpAt hmy2 hGp
    have hF2 := sps_MyFr_Fresh hmy2 hF
    have hfp2 := sps_MyFr_fp hmy2
    have hS2 : BitsAt B2 aA G.n S := fun v hv => by rw [hB2]; exact hS v hv
    have hJ2 : BitsAt B2 aJ G.n J := fun v hv => by rw [hB2]; exact hJ v hv
    have hrb := h3.choose_spec W O G r S J B2 ctx.hv ctx.hr ctx.hreach hGp2 hF2 hS2 hJ2 hJS
      (sps_ValB_mono hVB (by rw [hfp2]; exact sps_le1 _ _ _ _))
    refine XR.seqs_cons0 hrb (fun B3 h3' => ?_)
    obtain ⟨k3, f3, p3, nd3, fp3, e3, a3, j3, v31, v32, v33⟩ := h3'
    refine XR.seqs_cons0 (spi_setc sONE 1 B3) (fun B4 h4 => ?_); subst h4
    have hS3 : BitsAt B3 aA G.n S := fun v hv => by rw [a3]; exact hS2 v hv
    have hJ3 : BitsAt B3 aJ G.n J := fun v hv => by rw [j3]; exact hJ2 v hv
    refine XR.seqs_cons0 (sps_L_union hW G.n r S J _ (by simp; rw [if_neg (by decide), k3.2.2.2.1, hGp2.hn])
      hwin (by simp) (fun v hv => by simpa using hS3 v hv) (fun v hv => by simpa using hJ3 v hv) hJS)
      (fun B5 h5' => ?_)
    obtain ⟨e5, a5, b5, n5, -, f5⟩ := h5'
    have hmy5 : MyFr B3 B5 := sps_MyFr_of_scan sps_scanSc_lo (by simp) (by simp)
      (fun x hx => by
        have h2x : x ≠ sONE := by intro h; subst h; revert hx; decide
        simp [h2x]) e5 (fun s hs _ => a5 s hs) f5
    have k35 := sps_KeepX_trans (sps_KeepX_of_Keep k3) (sps_MyFr_KeepX hmy5)
    have hGp5 := sps_GpAt_of_KeepX hGp2 k35
    have hF5 := sps_MyFr_Fresh hmy5 f3
    have hI2 : IncAt B2 c0 := sps_MyFr_IncAt hmy2 hI
    have hI3 : IncAt B3 c0 := sps_IncAt_keep hI2 v31 v32 v33 k3.1 e3
    have hI5 : IncAt B5 c0 := sps_MyFr_IncAt hmy5 hI3
    have hP5 : B5.a aG sP0 = (fpOf B2 : ℤ) := by
      rw [hmy5.2.1 aG (by decide) (by decide)]; exact p3
    have hfp5 : fpOf B5 = fpOf B2 + nodeSz (bRoot (prepG G r) r S (listOf G.n J)) := by
      rw [sps_MyFr_fp hmy5, fp3]
    have hns := sps_nodeSz_bRoot (prepG G r) r S (listOf G.n J) (sps_listOf_length G.n J)
    have hRC := tS O (prepG G r) r S d (2 ^ i) ctx.hO ⟨ctx.hprep.2.1, ctx.hr⟩ hd1
      (Nat.one_le_two_pow) hreg hpass
    have hBH : BatchHyp O (prepG G r) r S (listOf G.n J) (2 ^ i) (testD (prepG G r).n d) :=
      ⟨ctx.hO, ⟨ctx.hprep.2.1, ctx.hr⟩, Nat.one_le_two_pow,
        by unfold testD terminalCoefficient
           exact Nat.mul_pos (Nat.mul_pos (by norm_num) hd1) (Nat.mul_pos (Nat.mul_pos (by norm_num) hd1) (by omega)),
        ⟨J, Finset.nonempty_iff_ne_empty.2 (fun h => hJne (by rw [h]; simp [listOf])), hJS, rfl⟩, hRC⟩
    have hJne' : listOf (prepG G r).n J ≠ [] := hJne
    have hL5 : B5.v gL = 2 ^ i := by
      rw [k35.2.2.2.2.2.1, hmy2.2.2 gL (by decide) (by decide), hL]
    have hP0 : 0 ≤ B5.a aG sP0 := by rw [hP5]; exact Nat.cast_nonneg _
    have hPz : (B5.a aG sP0).toNat + nodeSz (bRoot (prepG G r) r S (listOf G.n J)) ≤ fpOf B5 := by
      rw [hP5, Int.toNat_natCast, hfp5]
    have hNd : NodeAtI B5 (B5.a aG sP0).toNat (bRoot (prepG G r) r S (listOf G.n J)) := by
      rw [hP5, Int.toNat_natCast]; exact sps_NodeAtI_e nd3 hmy5.1
    have hbx : btX O (prepG G r) r (2 ^ i) S J = flowVolume (batchRes O (prepG G r) r S (listOf G.n J)
        (2 ^ i)).1 + (batchRes O (prepG G r) r S (listOf G.n J) (2 ^ i)).1.length + msz (prepG G r) + 1 := by
      unfold btX btOf; rw [if_neg hJne']; rfl
    have hbo : btOf O (prepG G r) r (2 ^ i) S J = batchRes O (prepG G r) r S (listOf G.n J) (2 ^ i) := by
      unfold btOf; rw [if_neg hJne']; rfl
    have hbt := h5.choose_spec W O G r (2 ^ i) (testD (prepG G r).n d) S (listOf G.n J) c0 B5 ctx.hv
      ctx.hr ctx.hreach hBH hGp5 hF5 hL5 hI5 hc0 hP0 hPz hNd (Nat.pow_le_pow_right (by norm_num) ctx.hi)
      (sps_ValB_mono hVB (by rw [hfp5, hfp2, ← hbx]; exact sps_le2 _ _ _ _ _ hns))
    refine XR.seqs_cons hbt (fun tr6 B6 h6 => ?_)
    obtain ⟨t6, k6, f6, fp6, e6, a6, i6⟩ := h6
    have kB6 : KeepX B B6 := sps_KeepX_trans (sps_MyFr_KeepX hmy2)
      (sps_KeepX_trans k35 (sps_KeepX_of_Keep k6))
    refine XR.skip' ⟨by rw [hbo, t6]; simp, kB6, f6, fun j hj => ?_, ?_, by rw [hbo]; exact i6, ?_,
      sps_DZ_of_KeepX kB6 hDZ, fun v hv => by rw [a6]; exact b5 v hv, fun j hj => ?_⟩
    · have h2 : j < fpOf B2 := by rw [hfp2]; exact hj
      have h5j : j < fpOf B5 := by rw [hfp5]; omega
      rw [e6 j h5j, hmy5.1, e3 j h2, hmy2.1]
    · refine le_trans fp6 ?_; rw [hfp5, hfp2, hbx]; exact Nat.add_le_add (Nat.add_le_add_left hns _) le_rfl
    · rw [k6.2.2.2.2.2.2.1, sps_SFr_hi f5 sps_scanSc_lo gD (by decide)]
      simp only [ISt.setv_v, if_neg (show gD ≠ sONE by decide)]
      rw [k3.2.2.2.2.2.2.1, hB2]; simp only [ISt.setv_v, if_neg (show gD ≠ sV by decide)]
    · rw [a6, n5 j hj]; simp only [ISt.setv_a]; rw [a3]; rfl
  ·
    have hJe : J = ∅ := by
      rw [hV2] at hge; exact Finset.card_eq_zero.1 (by omega)
    subst hJe
    have hle : listOf (prepG G r).n (∅ : Finset ℕ) = [] := by simp [listOf]
    have hbo : btOf O (prepG G r) r (2 ^ i) S ∅ = ([], []) := by unfold btOf; rw [if_pos hle]
    refine XR.skip' ⟨by rw [hbo], ?_, ?_, fun j _ => by simp, ?_, ?_, by simp [show gD ≠ sV by decide], ?_, ?_,
      fun j _ => by simp⟩
    · exact sps_MyFr_KeepX ⟨rfl, fun _ _ _ => rfl, fun x hx _ => by
        have : x ≠ sV := by intro h; subst h; revert hx; decide
        simp [this]⟩
    · exact sps_MyFr_Fresh ⟨rfl, fun _ _ _ => rfl, fun x hx _ => by
        have : x ≠ sV := by intro h; subst h; revert hx; decide
        simp [this]⟩ hF
    · have : fpOf ((B.setv sV 0).setv sV ((B.setv sV 0).v sV - (B.setv sV 0).v sCNT)) = fpOf B := by
        unfold fpOf; simp [show gFP ≠ sV by decide]
      rw [this]; omega
    · rw [hbo]; refine sps_MyFr_IncAt ⟨rfl, fun _ _ _ => rfl, fun x hx _ => ?_⟩ hI
      have : x ≠ sV := by intro h; subst h; revert hx; decide
      simp [this]
    · exact ⟨fun i => by simpa using hDZ.1 i, fun i => by simpa using hDZ.2 i⟩
    · intro v hv; simpa using hS v hv

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem sps_Jg_sub (Tf : ℕ → Finset ℕ) (n r g : ℕ) (S : Finset ℕ) : Jg Tf n r g S ⊆ regionS n r S := by
  unfold Jg; split_ifs
  · exact Finset.inter_subset_right
  · exact le_rfl

def passB (bbp rootb batch : HS) : HS :=
  seqs [P1, P2 bbp, P3 rootb batch, .setc sCL 1, .sub sCL sCL gD]

theorem sps_passB {PT : List TrulySubcubicAPSP.Instr} {bbp rootb batch : HS} (h1 : BBPhaseSpec PT bbp)
    (h3 : RootSpec rootb) (h5 : BatchSpec batch) (tS : TestSound) {G : IntegerInput} {r i : ℕ}
    {T : ℕ → ℕ} (ctx : SCtx PT W O G r i T) (d : ℕ) (S : Finset ℕ) (c0 : ℕ × List ℕ) (C : ISt)
    (hGp : GpAt C G r) (hF : Fresh C) (hDZ : DZ C) (hL : C.v gL = 2 ^ i) (hI : IncAt C c0)
    (hc0 : c0.1 ≤ tcap G) (hS : BitsAt C aA G.n S) (hd : C.v gD = d) (hd1 : 1 ≤ d) (hdn : d ≤ G.n)
    (hreg : regionS G.n r S ≠ ∅) (hpass : testPass O (prepG G r) r S d (2 ^ i))
    (hwB : h1.choose_spec.choose ≤ W)
    (hws : (h1.choose_spec.choose * (fpOf C + G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4))
    (hVB : ValB W G (fpOf C + h1.choose * (msz (prepG G r) + 8) + (h3.choose + 6) * (msz (prepG G r) + 1) +
      h5.choose * btX O (prepG G r) r (2 ^ i) S
        (Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r (max 1 (d / 2)) S))) :
    XR W O (passB bbp rootb batch) C ((d * 107 + 100) +
        (((if 1 < max 1 (d / 2) then h1.choose * bbCost (T (max 1 (d / 2))) (msz (prepG G r)) else 0) +
          G.n * 407 + 50) +
        ((h3.choose * (msz (prepG G r) + 1) + G.n * 207 + 50 +
          h5.choose * btX O (prepG G r) r (2 ^ i) S
            (Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r (max 1 (d / 2)) S)) +
        (cC 1 + (1 + 0))))) (fun tr C' =>
      tr = (btOf O (prepG G r) r (2 ^ i) S
        (Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r (max 1 (d / 2)) S)).1 ∧
      KeepX C C' ∧ Fresh C' ∧ DZ C' ∧ (∀ j < fpOf C, C'.e j = C.e j) ∧
      fpOf C' ≤ fpOf C + (if 1 < max 1 (d / 2) then h1.choose * (msz (prepG G r) + 8) else 0) +
        6 * (msz (prepG G r) + 1) + h5.choose * btX O (prepG G r) r (2 ^ i) S
          (Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r (max 1 (d / 2)) S) ∧
      IncAt C' (bestOf c0 (btOf O (prepG G r) r (2 ^ i) S
        (Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r (max 1 (d / 2)) S)).2) ∧
      C'.v gD = (max 1 (d / 2) : ℕ) ∧
      BitsAt C' aA G.n (S ∪ Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r (max 1 (d / 2)) S) ∧
      (∀ j, G.n ≤ j → C'.a aA j = C.a aA j) ∧ C'.v sCL = 1 - (max 1 (d / 2) : ℕ)) := by
  have hW := ctx.hW
  have hwd : Win W d := sps_ValB_win hVB d (by omega)
  unfold passB
  refine XR.seqs_cons0 (sps_P1 hW d C hd hwd) (fun C1 h1' => ?_)
  obtain ⟨my1, a1, g1, v1⟩ := h1'
  set g := max 1 (d / 2) with hg
  have hg1 : 1 ≤ g := le_max_left _ _
  have hgn : g ≤ G.n := by
    have : d / 2 ≤ d := Nat.div_le_self d 2
    rw [hg]; exact max_le (by omega) (by omega)
  have hfp1 := sps_MyFr_fp my1
  have hGp1 := sps_MyFr_GpAt my1 hGp
  have hF1 := sps_MyFr_Fresh my1 hF
  have hDZ1 := sps_DZ_of_KeepX (sps_MyFr_KeepX my1) hDZ
  have hL1 : C1.v gL = 2 ^ i := by rw [my1.2.2 gL (by decide) (by decide), hL]
  have hS1 : BitsAt C1 aA G.n S := fun v hv => by rw [a1]; exact hS v hv
  refine XR.seqs_cons0 (sps_P2 h1 ctx g S C1 hGp1 hF1 hDZ1 hL1 g1 hg1 hgn v1 hS1 hwB
    (by rw [hfp1]; exact hws) (sps_ValB_mono hVB (by rw [hfp1]; omega))) (fun C2 h2' => ?_)
  obtain ⟨k2, fp2, a2, g2, dz2, j2, c2⟩ := h2'
  have hGp2 := sps_GpAt_of_KeepX hGp1 k2.1
  have hI2 : IncAt C2 c0 := sps_PhK_IncAt k2 (sps_MyFr_IncAt my1 hI)
  have hL2 : C2.v gL = 2 ^ i := by rw [k2.1.2.2.2.2.2.1, hL1]
  have hS2 : BitsAt C2 aA G.n S := fun v hv => by rw [a2]; exact hS1 v hv
  have hbg : (if 1 < g then h1.choose * (msz (prepG G r) + 8) else 0) ≤ h1.choose * (msz (prepG G r) + 8) := by
    split_ifs <;> omega
  refine XR.seqs_cons (sps_P3 h3 h5 tS ctx d S _ c0 C2 hGp2 k2.2.1 dz2 hL2 hI2 hc0 hS2 j2
    (sps_Jg_sub _ _ _ _ _) c2 hd1 hreg hpass (sps_ValB_mono hVB (by rw [hfp1] at fp2; omega)))
    (fun tr3 C3 h3' => ?_)
  obtain ⟨t3, k3, f3, e3, fp3, i3, g3, dz3, b3, n3⟩ := h3'
  refine XR.seqs_cons0 (spi_setc sCL 1 C3) (fun C4 h4 => ?_); subst h4
  refine XR.seqs_cons (spi_sub sCL sCL gD _) (fun tr5 C5 h5' => ?_)
  obtain ⟨rfl, rfl⟩ := h5'
  have my45 : MyFr C3 ((C3.setv sCL 1).setv sCL ((C3.setv sCL 1).v sCL - (C3.setv sCL 1).v gD)) :=
    ⟨rfl, fun _ _ _ => rfl, fun x hx _ => by
      have : x ≠ sCL := by intro h; subst h; revert hx; decide
      simp [this]⟩
  have kC : KeepX C ((C3.setv sCL 1).setv sCL ((C3.setv sCL 1).v sCL - (C3.setv sCL 1).v gD)) :=
    sps_KeepX_trans (sps_MyFr_KeepX my1) (sps_KeepX_trans k2.1 (sps_KeepX_trans k3 (sps_MyFr_KeepX my45)))
  have hgD3 : C3.v gD = g := by rw [g3, g2]
  refine XR.skip' ⟨by simp [t3], kC, sps_MyFr_Fresh my45 f3, sps_DZ_of_KeepX kC hDZ, fun j hj => ?_,
    ?_, sps_MyFr_IncAt my45 i3, by simp [show gD ≠ sCL by decide, hgD3],
    fun v hv => by simpa using b3 v hv, fun j hj => ?_, by simp [hgD3, show gD ≠ sCL by decide]⟩
  · have h1j : j < fpOf C1 := by rw [hfp1]; exact hj
    simp only [ISt.setv_e]
    rw [e3 j (lt_of_lt_of_le h1j k2.1.1), k2.2.2.1 j h1j, my1.1]
  · rw [sps_MyFr_fp my45]; rw [hfp1] at fp2; omega
  · simp only [ISt.setv_a]; rw [n3 j hj, a2, a1]

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

structure SHyp (G : IntegerInput) (r i d : ℕ) (S : Finset ℕ) (c0 : ℕ × List ℕ) (B : ISt) : Prop where
  gp : GpAt B G r
  fr : Fresh B
  dz : DZ B
  inc : IncAt B c0
  c0t : c0.1 ≤ tcap G
  hL : B.v gL = 2 ^ i
  hd : B.v gD = d
  d1 : 1 ≤ d
  dn : d ≤ G.n
  bits : BitsAt B aA G.n S

def BPost (PT : List TrulySubcubicAPSP.Instr) (W : ℕ) (O : IntegerQuery → IntegerAnswer)
    (G : IntegerInput) (r i : ℕ) (T : ℕ → ℕ) (K d : ℕ) (S : Finset ℕ) (c0 : ℕ × List ℕ) (B : ISt)
    (tr : List IntegerQuery) (B' : ISt) : Prop :=
  tr = (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S).trace ∧
  KeepX B B' ∧ Fresh B' ∧ DZ B' ∧ (∀ j < fpOf B, B'.e j = B.e j) ∧
  fpOf B' ≤ fpOf B + K * sParts T (msz (prepG G r))
    (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S) ∧
  IncAt B' (bestOf c0 (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S).cands) ∧
  (∀ j, G.n ≤ j → B'.a aA j = B.a aA j) ∧ ChenCapacityTerminals.Exact.SPI.InR W (B'.v sCL) ∧
  (B'.v sCL < 0 ↔ stCont O (prepG G r) r (2 ^ i) d S) ∧
  (stCont O (prepG G r) r (2 ^ i) d S → SHyp G r i (max 1 (d / 2))
    (S ∪ stJ (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r).n r d S)
    (bestOf c0 (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S).cands) B')

theorem sps_sP_ge (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L d : ℕ) (S : Finset ℕ) (T : ℕ → ℕ) (Mz : ℕ) :
    Mz + 1 ≤ sParts T Mz (stageHead O Tf Gp r L d S) := by
  unfold sParts; rw [sps_stageHead_stg]; omega

theorem sps_sP_fail (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L d : ℕ) (S : Finset ℕ) (T : ℕ → ℕ) (Mz : ℕ) (hreg : regionS Gp.n r S ≠ ∅)
    (hf : ¬ testPass O Gp r S d L) :
    stageHead O Tf Gp r L d S = ⟨[testQ Gp r S d L], [], 1, []⟩ := by
  unfold stageHead; rw [if_neg hreg, if_pos hf]

theorem sps_sH_pass (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L d : ℕ) (S : Finset ℕ) (hreg : regionS Gp.n r S ≠ ∅) (hp : testPass O Gp r S d L) :
    stageHead O Tf Gp r L d S = ⟨testQ Gp r S d L :: (btOf O Gp r L S (stJ Tf Gp.n r d S)).1,
      (btOf O Gp r L S (stJ Tf Gp.n r d S)).2, 1,
      if 1 < max 1 (d / 2) then [(L, max 1 (d / 2))] else []⟩ := by
  unfold stageHead btOf; rw [if_neg hreg, if_neg (not_not.2 hp)]

theorem sps_sP_pass (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L d : ℕ) (S : Finset ℕ) (T : ℕ → ℕ) (hreg : regionS Gp.n r S ≠ ∅)
    (hp : testPass O Gp r S d L) :
    sParts T (msz Gp) (stageHead O Tf Gp r L d S) = flowVolume [testQ Gp r S d L] + 1 +
      btX O Gp r L S (stJ Tf Gp.n r d S) +
      (if 1 < max 1 (d / 2) then bbCost (T (max 1 (d / 2))) (msz Gp) else 0) := by
  rw [sps_sH_pass O Tf Gp r L d S hreg hp]
  unfold sParts btX
  have : flowVolume (testQ Gp r S d L :: (btOf O Gp r L S (stJ Tf Gp.n r d S)).1) =
      flowVolume [testQ Gp r S d L] + flowVolume (btOf O Gp r L S (stJ Tf Gp.n r d S)).1 := by
    rw [← sps_flowVolume_append]; rfl
  rw [this]
  split_ifs <;> simp <;> ring

noncomputable def kB {PT : List TrulySubcubicAPSP.Instr} {bbp rootb test batch : HS}
    (h1 : BBPhaseSpec PT bbp) (h3 : RootSpec rootb) (h4 : TestSpec test) (h5 : BatchSpec batch) : ℕ :=
  10 * (h1.choose + h3.choose + h4.choose + h5.choose) + 3000

theorem sps_ar_pass (c1 c3 c4 c5 M n d X Y bb cbb cfp fvT : ℕ) (hn : n ≤ M) (hd : d ≤ n)
    (hX : M + 1 ≤ X) (hY : Y = fvT + 1 + X + bb) (hcbb : cbb ≤ c1 * bb) :
    c3 * (M + 1) + (c4 * (M + 1) + (200 + ((d * 107 + 100) + ((cbb + n * 407 + 50) +
      ((c3 * (M + 1) + n * 207 + 50 + c5 * X) + 10))))) ≤
      (10 * (c1 + c3 + c4 + c5) + 3000) * Y := by
  have a1 : c3 * (M + 1) ≤ c3 * Y := Nat.mul_le_mul_left _ (by omega)
  have a2 : c4 * (M + 1) ≤ c4 * Y := Nat.mul_le_mul_left _ (by omega)
  have a3 : c5 * X ≤ c5 * Y := Nat.mul_le_mul_left _ (by omega)
  have a4 : c1 * bb ≤ c1 * Y := Nat.mul_le_mul_left _ (by omega)
  have e : (10 * (c1 + c3 + c4 + c5) + 3000) * Y =
      10 * (c1 * Y) + 10 * (c3 * Y) + 10 * (c4 * Y) + 10 * (c5 * Y) + 3000 * Y := by ring
  rw [e]; omega

theorem sps_ar_fpass (c1 c3 c4 c5 M X Y bb ns cfp : ℕ) (hns : ns ≤ 6 * (M + 1))
    (hX : M + 1 ≤ X) (hY : X + bb ≤ Y) (hcfp : cfp ≤ c1 * (M + 8)) (hb1 : cfp ≤ c1 * bb ∨ bb = bb) :
    ns + c4 * (M + 1) + cfp + 6 * (M + 1) + c5 * X ≤ (10 * (c1 + c3 + c4 + c5) + 3000) * Y := by
  have a2 : c4 * (M + 1) ≤ c4 * Y := Nat.mul_le_mul_left _ (by omega)
  have a3 : c5 * X ≤ c5 * Y := Nat.mul_le_mul_left _ (by omega)
  have a4 : c1 * (M + 8) ≤ 8 * (c1 * Y) := by
    have : M + 8 ≤ 8 * Y := by omega
    calc c1 * (M + 8) ≤ c1 * (8 * Y) := Nat.mul_le_mul_left _ this
      _ = 8 * (c1 * Y) := by ring
  have e : (10 * (c1 + c3 + c4 + c5) + 3000) * Y =
      10 * (c1 * Y) + 10 * (c3 * Y) + 10 * (c4 * Y) + 10 * (c5 * Y) + 3000 * Y := by ring
  rw [e]; omega

theorem sps_ar_fail (c1 c3 c4 c5 M Y : ℕ) (hY : M + 1 ≤ Y) :
    c3 * (M + 1) + (c4 * (M + 1) + 200) ≤ (10 * (c1 + c3 + c4 + c5) + 3000) * Y ∧
    6 * (M + 1) + c4 * (M + 1) ≤ (10 * (c1 + c3 + c4 + c5) + 3000) * Y := by
  have a1 : c3 * (M + 1) ≤ c3 * Y := Nat.mul_le_mul_left _ hY
  have a2 : c4 * (M + 1) ≤ c4 * Y := Nat.mul_le_mul_left _ hY
  have e : (10 * (c1 + c3 + c4 + c5) + 3000) * Y =
      10 * (c1 * Y) + 10 * (c3 * Y) + 10 * (c4 * Y) + 10 * (c5 * Y) + 3000 * Y := by ring
  rw [e]; constructor <;> omega

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem sps_cC7 : cC 7 = 8 := by decide

theorem sps_ValB_win7 {G : IntegerInput} {FP : ℕ} (h : ValB W G FP) : Win W 7 := by
  unfold ValB at h; unfold Win
  have a : 1 ≤ (FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 :=
    Nat.mul_pos (by omega) (pow_pos (by omega) _)
  have e : 2 ^ 20 * ((FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6) =
      2 ^ 20 * (FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6 := by ring
  have : 2 ^ 20 ≤ 2 ^ 20 * ((FP + 1) * (G.n + G.arcs.length + tcap G + 2) ^ 6) :=
    Nat.le_mul_of_pos_right _ a
  omega

def tpB : HS := seqs [.setc sX 7, .aget sT aG sX, .setc sONE 1, .sub sT sT sONE]

theorem sps_tpB (A : ISt) (hw : Win W 7) :
    XR W O tpB A (cC 7 + (30 + (cC 1 + (1 + 0)))) (fun tr A' => tr = [] ∧ MyFr A A' ∧
      A'.a = A.a ∧ A'.v sT = A.a aG 7 - 1 ∧ A'.v gD = A.v gD) := by
  unfold tpB
  refine XR.seqs_cons0 (spi_setc sX 7 A) (fun A1 h => ?_); subst h
  refine XR.seqs_cons0 (spi_aget sT aG sX _ (by simp) (by simpa using hw)) (fun A2 h => ?_); subst h
  refine XR.seqs_cons0 (spi_setc sONE 1 _) (fun A3 h => ?_); subst h
  refine XR.seqs_cons0 (spi_sub sT sT sONE _) (fun A4 h => ?_); subst h
  refine XR.skip' ⟨rfl, ⟨rfl, fun _ _ _ => rfl, fun x hx _ => ?_⟩, rfl,
    by simp [show sT ≠ sONE by decide], by simp [show gD ≠ sT by decide, show gD ≠ sONE by decide,
      show gD ≠ sX by decide]⟩
  have h1 : x ≠ sX := by intro h; subst h; revert hx; decide
  have h2 : x ≠ sT := by intro h; subst h; revert hx; decide
  have h3 : x ≠ sONE := by intro h; subst h; revert hx; decide
  simp [h1, h2, h3]

theorem sps_ar_fp2 (c1 c3 c4 c5 M X Y ns : ℕ) (hns : ns ≤ 6 * (M + 1))
    (hX : M + 1 ≤ X) (hY : X ≤ Y) :
    ns + c4 * (M + 1) + c1 * (M + 8) + (c3 + 6) * (M + 1) + c5 * X ≤
      (10 * (c1 + c3 + c4 + c5) + 3000) * Y := by
  have a1 : c3 * (M + 1) ≤ c3 * Y := Nat.mul_le_mul_left _ (by omega)
  have a2 : c4 * (M + 1) ≤ c4 * Y := Nat.mul_le_mul_left _ (by omega)
  have a3 : c5 * X ≤ c5 * Y := Nat.mul_le_mul_left _ (by omega)
  have a4 : c1 * (M + 8) ≤ 8 * (c1 * Y) := by
    have : M + 8 ≤ 8 * Y := by omega
    calc c1 * (M + 8) ≤ c1 * (8 * Y) := Nat.mul_le_mul_left _ this
      _ = 8 * (c1 * Y) := by ring
  have e1 : (c3 + 6) * (M + 1) = c3 * (M + 1) + 6 * (M + 1) := by ring
  have e : (10 * (c1 + c3 + c4 + c5) + 3000) * Y =
      10 * (c1 * Y) + 10 * (c3 * Y) + 10 * (c4 * Y) + 10 * (c5 * Y) + 3000 * Y := by ring
  rw [e, e1]; omega

def stageB (bbp rootb test batch : HS) : HS :=
  seqs [rootb, test, tpB, .ite sT (.setc sCL 0) (passB bbp rootb batch)]

theorem sps_stageB {PT : List TrulySubcubicAPSP.Instr} {bbp rootb test batch : HS}
    (h1 : BBPhaseSpec PT bbp) (h3 : RootSpec rootb) (h4 : TestSpec test) (h5 : BatchSpec batch)
    (tS : TestSound) {G : IntegerInput} {r i : ℕ} {T : ℕ → ℕ} (ctx : SCtx PT W O G r i T)
    (d : ℕ) (S : Finset ℕ) (c0 : ℕ × List ℕ) (D : ISt) (hy : SHyp G r i d S c0 D)
    (hJ0 : BitsAt D aJ G.n ∅) (hreg : regionS G.n r S ≠ ∅) (hwB : h1.choose_spec.choose ≤ W)
    (hws : (h1.choose_spec.choose * (fpOf D + kB h1 h3 h4 h5 * sParts T (msz (prepG G r))
      (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S) +
      G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4))
    (hVB : ValB W G (fpOf D + kB h1 h3 h4 h5 * sParts T (msz (prepG G r))
      (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S))) :
    XR W O (stageB bbp rootb test batch) D (kB h1 h3 h4 h5 * sParts T (msz (prepG G r))
      (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S))
      (BPost PT W O G r i T (kB h1 h3 h4 h5) d S c0 D) := by
  have hW := ctx.hW
  have hnM : G.n ≤ msz (prepG G r) := Nat.le_add_right _ _
  have hsP1 := sps_sP_ge O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S T
    (msz (prepG G r))
  have hreg' : regionS (prepG G r).n r S ≠ ∅ := hreg
  have hJst : stJ (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r).n r d S =
      Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r (max 1 (d / 2)) S := rfl
  have hpE := fun hp => sps_sP_pass O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S T
    hreg' hp
  generalize hsP : sParts T (msz (prepG G r))
    (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S) = sP at hsP1 hpE hws hVB ⊢
  have hf : h3.choose * (msz (prepG G r) + 1) + (h4.choose * (msz (prepG G r) + 1) + 200) ≤
      kB h1 h3 h4 h5 * sP ∧ 6 * (msz (prepG G r) + 1) + h4.choose * (msz (prepG G r) + 1) ≤
      kB h1 h3 h4 h5 * sP :=
    sps_ar_fail h1.choose h3.choose h4.choose h5.choose (msz (prepG G r)) sP hsP1
  have hle0 : listOf G.n (∅ : Finset ℕ) = [] := by simp [listOf]
  have hg1 : 1 ≤ max 1 (d / 2) := le_max_left _ _
  have hgn : max 1 (d / 2) ≤ G.n := by
    have : d / 2 ≤ d := Nat.div_le_self d 2
    have := hy.d1; have := hy.dn
    exact max_le (by omega) (by omega)
  refine XR.mono (c := h3.choose * (msz (prepG G r) + 1) + (h4.choose * (msz (prepG G r) + 1) +
    ((cC 7 + (30 + (cC 1 + (1 + 0)))) + (max (cC 0) (if testPass O (prepG G r) r S d (2 ^ i) then
      ((d * 107 + 100) +
        (((if 1 < max 1 (d / 2) then h1.choose * bbCost (T (max 1 (d / 2))) (msz (prepG G r)) else 0) +
          G.n * 407 + 50) +
        ((h3.choose * (msz (prepG G r) + 1) + G.n * 207 + 50 +
          h5.choose * btX O (prepG G r) r (2 ^ i) S
            (Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r (max 1 (d / 2)) S)) +
        (cC 1 + (1 + 0))))) else 0) + 5 + 0)))) ?h ?hc (fun _ _ h => h)
  case hc =>
    by_cases hp : testPass O (prepG G r) r S d (2 ^ i)
    · rw [if_pos hp]
      have e := hpE hp
      rw [hJst] at e
      have hX : msz (prepG G r) + 1 ≤ btX O (prepG G r) r (2 ^ i) S
          (Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r (max 1 (d / 2)) S) := by unfold btX; omega
      have := sps_ar_pass h1.choose h3.choose h4.choose h5.choose (msz (prepG G r)) G.n d _ sP
        (if 1 < max 1 (d / 2) then bbCost (T (max 1 (d / 2))) (msz (prepG G r)) else 0)
        (if 1 < max 1 (d / 2) then h1.choose * bbCost (T (max 1 (d / 2))) (msz (prepG G r)) else 0)
        0 _ hnM hy.dn hX e (by split_ifs <;> simp)
      have hk : kB h1 h3 h4 h5 = 10 * (h1.choose + h3.choose + h4.choose + h5.choose) + 3000 := rfl
      rw [hk]; simp only [cC_0, cC_1, sps_cC7]
      omega
    · rw [if_neg hp]
      have := hf.1
      simp only [cC_0, cC_1, sps_cC7]
      omega
  case h =>
  unfold stageB
  have hrb := h3.choose_spec W O G r S ∅ D ctx.hv ctx.hr ctx.hreach hy.gp hy.fr hy.bits hJ0
    (Finset.empty_subset _) (sps_ValB_mono hVB (by omega))
  refine XR.seqs_cons0 hrb (fun D1 h1' => ?_)
  obtain ⟨k1, f1, p1, nd1, fp1, e1, a1, j1, v11, v12, v13⟩ := h1'
  rw [hle0] at nd1 fp1
  have hns := sps_nodeSz_bRoot (prepG G r) r S [] (by simp)
  have hGp1 := sps_GpAt_of_Keep hy.gp k1
  have hL1 : D1.v gL = 2 ^ i := by rw [k1.2.2.2.2.2.1, hy.hL]
  have hd1 : D1.v gD = d := by rw [k1.2.2.2.2.2.2.1, hy.hd]
  have hP0 : 0 ≤ D1.a aG sP0 := by rw [p1]; exact Nat.cast_nonneg _
  have hPz : (D1.a aG sP0).toNat + nodeSz (bRoot (prepG G r) r S []) ≤ fpOf D1 := by
    rw [p1, Int.toNat_natCast, fp1]
  have hNd : NodeAtI D1 (D1.a aG sP0).toNat (bRoot (prepG G r) r S []) := by
    rw [p1, Int.toNat_natCast]; exact nd1
  have hte := h4.choose_spec W O G r (2 ^ i) d S D1 ctx.hv ctx.hr ctx.hO ctx.hreach hGp1 f1 hL1 hd1
    Nat.one_le_two_pow hy.d1 hy.dn hreg hPz hP0 hNd (Nat.pow_le_pow_right (by norm_num) ctx.hi)
    (sps_ValB_mono hVB (by rw [fp1]; omega))
  refine XR.seqs_cons hte (fun tr2 D2 h2' => ?_)
  obtain ⟨t2, k2, f2, fp2, e2, a2, v21, v22, v23, g2, tp2⟩ := h2'
  subst t2
  have tp2' : D2.a aG 7 = if testPass O (prepG G r) r S d (2 ^ i) then 1 else 0 := tp2
  refine XR.seqs_cons0 (sps_tpB D2 (sps_ValB_win7 hVB)) (fun D6 h6 => ?_)
  obtain ⟨my6, ar6, sT6, gD6⟩ := h6
  have pk1 : PhK D D1 := ⟨sps_KeepX_of_Keep k1, f1, e1, v11, v12, v13⟩
  have pk2 : PhK D1 D2 := ⟨sps_KeepX_of_Keep k2, f2, e2, v21, v22, v23⟩
  have pk6 : PhK D D6 := sps_PhK_trans (sps_PhK_trans pk1 pk2) (sps_PhK_of_MyFr my6 f2)
  have hfp6 : fpOf D6 = fpOf D2 := sps_MyFr_fp my6
  have hfpD6 : fpOf D6 ≤ fpOf D + nodeSz (bRoot (prepG G r) r S []) +
      h4.choose * (msz (prepG G r) + 1) := by rw [hfp6]; rw [fp1] at fp2; omega
  have hA6 : D6.a aA = D.a aA := by rw [ar6, a2, a1]
  have hInR : ChenCapacityTerminals.Exact.SPI.InR W (D6.v sT) := by
    rw [sT6, tp2']; split_ifs
    · simpa using (spi_InR_zero (W := W))
    · simpa using (spi_InR_neg_one (W := W))
  refine sps_seqs1 (XR.ite (by omega) hInR (fun hlt => ?_) (fun hnlt => ?_))
  ·
    have hp : ¬ testPass O (prepG G r) r S d (2 ^ i) := by
      intro hp; rw [sT6, tp2', if_pos hp] at hlt; norm_num at hlt
    refine XR.mono (spi_setc sCL 0 D6) le_rfl (fun tr A h => ?_)
    obtain ⟨rfl, rfl⟩ := h
    have my7 : MyFr D6 (D6.setv sCL 0) := ⟨rfl, fun _ _ _ => rfl, fun x hx _ => by
      have : x ≠ sCL := by intro h; subst h; revert hx; decide
      simp [this]⟩
    have pk7 := sps_PhK_trans pk6 (sps_PhK_of_MyFr my7 pk6.2.1)
    have hH := sps_sP_fail O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S T
      (msz (prepG G r)) hreg' hp
    unfold BPost; rw [hsP, hH]
    refine ⟨by simp, pk7.1, pk7.2.1, sps_DZ_of_KeepX pk7.1 hy.dz, pk7.2.2.1, ?_,
      sps_PhK_IncAt pk7 hy.inc, fun j _ => by simp [hA6], by simpa using (spi_InR_zero (W := W)),
      ?_, fun h => absurd h.2.1 hp⟩
    · rw [sps_MyFr_fp my7]; have := hf.2; omega
    · constructor
      · intro h; simp at h
      · intro h; exact absurd h.2.1 hp
  ·
    have hp : testPass O (prepG G r) r S d (2 ^ i) := by
      by_contra hp; rw [sT6, tp2', if_neg hp] at hnlt; norm_num at hnlt
    rw [if_pos hp]
    have e := hpE hp
    rw [hJst] at e
    have hX : msz (prepG G r) + 1 ≤ btX O (prepG G r) r (2 ^ i) S
        (Jg (tfOf PT W (prepG G r) r (2 ^ i)) G.n r (max 1 (d / 2)) S) := by unfold btX; omega
    have hk : kB h1 h3 h4 h5 = 10 * (h1.choose + h3.choose + h4.choose + h5.choose) + 3000 := rfl
    have har := sps_ar_fp2 h1.choose h3.choose h4.choose h5.choose (msz (prepG G r)) _ sP _ hns hX
      (by omega)
    rw [← hk] at har
    have hGp6 := sps_GpAt_of_KeepX hy.gp pk6.1
    have hL6 : D6.v gL = 2 ^ i := by rw [pk6.1.2.2.2.2.2.1, hy.hL]
    have hd6 : D6.v gD = d := by rw [gD6, k2.2.2.2.2.2.2.1, hd1]
    refine XR.mono (sps_passB h1 h3 h5 tS ctx d S c0 D6 hGp6 pk6.2.1
      (sps_DZ_of_KeepX pk6.1 hy.dz) hL6 (sps_PhK_IncAt pk6 hy.inc) hy.c0t
      (fun v hv => by rw [hA6]; exact hy.bits v hv) hd6 hy.d1 hy.dn hreg hp hwB
      (sps_ws_mono hws (by omega)) (sps_ValB_mono hVB (by omega))) le_rfl (fun tr C' hC => ?_)
    obtain ⟨t, kC, fC, dzC, eC, fpC, iC, gC, bC, aC, clC⟩ := hC
    have hH := sps_sH_pass O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S hreg' hp
    have kDC := sps_KeepX_trans pk6.1 kC
    have hwg := sps_lt_of_win (sps_ValB_win hVB (max 1 (d / 2)) (by omega))
    have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
    unfold BPost; rw [hsP, hH, hJst]
    refine ⟨by rw [t]; rfl, kDC, fC, dzC, fun j hj => ?_, ?_, iC, fun j hj => by rw [aC j hj, hA6],
      ?_, ?_, fun _ => ⟨sps_GpAt_of_KeepX hy.gp kDC, fC, dzC, iC, (sps_bestOf_le c0 _).trans hy.c0t,
        by rw [kDC.2.2.2.2.2.1, hy.hL], gC, hg1, hgn, bC⟩⟩
    · rw [eC j (lt_of_lt_of_le hj pk6.1.1), pk6.2.2.1 j hj]
    · have hb : (if 1 < max 1 (d / 2) then h1.choose * (msz (prepG G r) + 8) else 0) ≤
          h1.choose * (msz (prepG G r) + 8) := by split_ifs <;> omega
      have h6 : 6 * (msz (prepG G r) + 1) ≤ (h3.choose + 6) * (msz (prepG G r) + 1) :=
        Nat.mul_le_mul_right _ (by omega)
      omega
    · rw [clC]; constructor <;> push_cast <;> omega
    · rw [clC]; unfold stCont
      constructor
      · intro h; exact ⟨hreg', hp, by push_cast at h; omega⟩
      · intro h; have := h.2.2; push_cast; omega

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem sps_sH_empty (O : IntegerQuery → IntegerAnswer) (Tf : ℕ → Finset ℕ) (Gp : IntegerInput)
    (r L d : ℕ) (S : Finset ℕ) (hreg : regionS Gp.n r S = ∅) :
    stageHead O Tf Gp r L d S = ⟨[], [], 1, []⟩ := by
  unfold stageHead; rw [if_pos hreg]

theorem sps_BPost_pre {PT : List TrulySubcubicAPSP.Instr} {G : IntegerInput} {r i : ℕ} {T : ℕ → ℕ}
    {K K' d : ℕ} {S : Finset ℕ} {c0 : ℕ × List ℕ} {D Ds B' : ISt} {tr : List IntegerQuery}
    (hK : K ≤ K') (hfr : ∀ x : Fin NV, 56 ≤ x.val → Ds.v x = D.v x) (he : Ds.e = D.e)
    (ha : ∀ s, s ≠ aJ → Ds.a s = D.a s) (h : BPost PT W O G r i T K d S c0 Ds tr B') :
    BPost PT W O G r i T K' d S c0 D tr B' := by
  have my : MyFr D Ds := ⟨he, fun t _ h2 => ha t h2, fun x hx _ => hfr x hx⟩
  have hfp := sps_MyFr_fp my
  obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := h
  refine ⟨p1, sps_KeepX_trans (sps_MyFr_KeepX my) p2, p3, p4, fun j hj => ?_, ?_, p7,
    fun j hj => by rw [p8 j hj, ha aA (by decide)], p9, p10, p11⟩
  · rw [hfp] at p5; rw [p5 j hj, he]
  · rw [hfp] at p6
    exact p6.trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hK) _)

def body (bbp rootb test batch : HS) : HS :=
  seqs [.setc sONE 1, .setc sZ 0, .setc sCNT 0, hfor sI sC gN sONE (scan0 false), .setc sV 0,
    .sub sV sV sCNT, .ite sV (stageB bbp rootb test batch) (.setc sCL 0)]

theorem sps_body {PT : List TrulySubcubicAPSP.Instr} {bbp rootb test batch : HS}
    (h1 : BBPhaseSpec PT bbp) (h3 : RootSpec rootb) (h4 : TestSpec test) (h5 : BatchSpec batch)
    (tS : TestSound) {G : IntegerInput} {r i : ℕ} {T : ℕ → ℕ} (ctx : SCtx PT W O G r i T)
    (d : ℕ) (S : Finset ℕ) (c0 : ℕ × List ℕ) (D : ISt) (hy : SHyp G r i d S c0 D)
    (hwB : h1.choose_spec.choose ≤ W)
    (hws : (h1.choose_spec.choose * (fpOf D + (kB h1 h3 h4 h5 + 1000) * sParts T (msz (prepG G r))
      (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S) +
      G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4))
    (hVB : ValB W G (fpOf D + (kB h1 h3 h4 h5 + 1000) * sParts T (msz (prepG G r))
      (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S))) :
    XR W O (body bbp rootb test batch) D ((kB h1 h3 h4 h5 + 1000) * sParts T (msz (prepG G r))
      (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S))
      (BPost PT W O G r i T (kB h1 h3 h4 h5 + 1000) d S c0 D) := by
  have hW := ctx.hW
  have hnM : G.n ≤ msz (prepG G r) := Nat.le_add_right _ _
  have hsP1 := sps_sP_ge O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S T
    (msz (prepG G r))
  have hwn : Win W G.n := sps_ValB_win hVB G.n (by omega)
  generalize hsP : sParts T (msz (prepG G r))
    (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S) = sP at hsP1 hws hVB ⊢
  have hKK : kB h1 h3 h4 h5 * sP ≤ (kB h1 h3 h4 h5 + 1000) * sP :=
    Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have hwsB : (h1.choose_spec.choose * (fpOf D + kB h1 h3 h4 h5 * sP +
      G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4) := sps_ws_mono hws (by omega)
  have hVBB : ValB W G (fpOf D + kB h1 h3 h4 h5 * sP) := sps_ValB_mono hVB (by omega)
  refine XR.mono (c := cC 1 + (cC 0 + (cC 0 + ((G.n * 207 + 10) + (cC 0 + (1 +
    (max (kB h1 h3 h4 h5 * sP) (cC 0) + 5 + 0))))))) ?h ?hc (fun _ _ h => h)
  case hc =>
    have e : (kB h1 h3 h4 h5 + 1000) * sP = kB h1 h3 h4 h5 * sP + 1000 * sP := by ring
    rw [e]; simp only [cC_0, cC_1]; omega
  case h =>
  unfold body
  refine XR.seqs_cons0 (spi_setc sONE 1 D) (fun D1 h => ?_); subst h
  refine XR.seqs_cons0 (spi_setc sZ 0 _) (fun D2 h => ?_); subst h
  refine XR.seqs_cons0 (spi_setc sCNT 0 _) (fun D3 h => ?_); subst h
  refine XR.seqs_cons0 (sps_L_scan0 hW false G.n r S _ (by simp [hy.gp.hn, show gN ≠ sCNT by decide, show gN ≠ sZ by decide, show gN ≠ sONE by decide])
    hwn ctx.hr (by simp [hy.gp.hr, show gR ≠ sCNT by decide, show gR ≠ sZ by decide,
      show gR ≠ sONE by decide]) (by simp [show sONE ≠ sCNT by decide, show sONE ≠ sZ by decide])
    (by simp [show sZ ≠ sCNT by decide]) (fun v hv => by simpa using hy.bits v hv))
    (fun D4 h4 => ?_)
  obtain ⟨e4, a4, j4, c4, f4⟩ := h4
  refine XR.seqs_cons0 (spi_setc sV 0 _) (fun D5 h => ?_); subst h
  refine XR.seqs_cons0 (spi_sub sV sV sCNT _) (fun D6 h => ?_); subst h

  have hhi : ∀ x : Fin NV, 56 ≤ x.val →
      ((D4.setv sV 0).setv sV ((D4.setv sV 0).v sV - (D4.setv sV 0).v sCNT)).v x = D.v x := by
    intro x hx
    have hxV : x ≠ sV := by intro h; subst h; revert hx; decide
    have hx1 : x ≠ sONE := by intro h; subst h; revert hx; decide
    have hx2 : x ≠ sZ := by intro h; subst h; revert hx; decide
    have hx3 : x ≠ sCNT := by intro h; subst h; revert hx; decide
    simp only [ISt.setv_v, if_neg hxV]
    rw [sps_SFr_hi f4 sps_scanSc_lo x hx]
    simp [hx1, hx2, hx3]
  have heD : ((D4.setv sV 0).setv sV ((D4.setv sV 0).v sV - (D4.setv sV 0).v sCNT)).e = D.e := by
    simp [e4]
  have haD : ∀ s, s ≠ aJ →
      ((D4.setv sV 0).setv sV ((D4.setv sV 0).v sV - (D4.setv sV 0).v sCNT)).a s = D.a s := by
    intro s hs; simp [a4 s hs]
  have hcnt : D4.v sCNT = ((regionS G.n r S).card : ℤ) := by rw [c4]; simp
  have hsV : ((D4.setv sV 0).setv sV ((D4.setv sV 0).v sV - (D4.setv sV 0).v sCNT)).v sV =
      -((regionS G.n r S).card : ℤ) := by
    simp [show sV ≠ sCNT by decide, show sCNT ≠ sV by decide, hcnt]
  generalize hDs : ((D4.setv sV 0).setv sV ((D4.setv sV 0).v sV - (D4.setv sV 0).v sCNT)) = Ds
    at hhi heD haD hsV
  have hcard : (regionS G.n r S).card ≤ G.n := by
    unfold regionS; exact (Finset.card_filter_le _ _).trans (by simp)
  have hInR : ChenCapacityTerminals.Exact.SPI.InR W (Ds.v sV) := by
    rw [hsV]
    have := sps_lt_of_win hwn
    have hpos : (0 : ℤ) < 2 ^ (W - 1) := by positivity
    constructor <;> push_cast <;> omega
  have my : MyFr D Ds := ⟨heD, fun t _ h2 => haD t h2, fun x hx _ => hhi x hx⟩
  refine sps_seqs1 (XR.ite (by omega) hInR (fun hlt => ?_) (fun hnlt => ?_))
  ·
    have hreg : regionS G.n r S ≠ ∅ := by
      intro h; rw [hsV, h] at hlt; simp at hlt
    have hy' : SHyp G r i d S c0 Ds :=
      ⟨sps_MyFr_GpAt my hy.gp, sps_MyFr_Fresh my hy.fr,
        sps_DZ_of_KeepX (sps_MyFr_KeepX my) hy.dz, sps_MyFr_IncAt my hy.inc, hy.c0t,
        by rw [hhi gL (by decide), hy.hL], by rw [hhi gD (by decide), hy.hd], hy.d1, hy.dn,
        fun v hv => by rw [haD aA (by decide)]; exact hy.bits v hv⟩
    have hJ0 : BitsAt Ds aJ G.n ∅ := by
      rw [← hDs]; intro v hv; simpa using j4 v hv
    have hfp := sps_MyFr_fp my
    refine XR.mono (sps_stageB h1 h3 h4 h5 tS ctx d S c0 Ds hy' hJ0 hreg hwB
      (by rw [hfp, hsP]; exact hwsB) (by rw [hfp, hsP]; exact hVBB)) (by rw [hsP]) (fun tr B' hB => ?_)
    exact sps_BPost_pre (Nat.le_add_right _ _) hhi heD haD hB
  ·
    have hreg : regionS G.n r S = ∅ := by
      rw [hsV] at hnlt; push_neg at hnlt
      have : (regionS G.n r S).card = 0 := by omega
      exact Finset.card_eq_zero.mp this
    refine XR.mono (spi_setc sCL 0 Ds) (by omega) (fun tr A h => ?_)
    obtain ⟨rfl, rfl⟩ := h
    have my7 : MyFr D (Ds.setv sCL 0) := sps_MyFr_trans my ⟨rfl, fun _ _ _ => rfl, fun x hx _ => by
      have : x ≠ sCL := by intro h; subst h; revert hx; decide
      simp [this]⟩
    have hH := sps_sH_empty O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S hreg
    have hnc : ¬ stCont O (prepG G r) r (2 ^ i) d S := fun h => h.1 hreg
    unfold BPost; rw [hsP, hH]
    refine ⟨rfl, sps_MyFr_KeepX my7, sps_MyFr_Fresh my7 hy.fr,
      sps_DZ_of_KeepX (sps_MyFr_KeepX my7) hy.dz, fun j _ => by rw [my7.1], ?_,
      sps_MyFr_IncAt my7 hy.inc, fun j _ => by simp [haD aA (by decide)],
      by simpa using (spi_InR_zero (W := W)), ?_, fun h => absurd h hnc⟩
    · rw [sps_MyFr_fp my7]; omega
    · constructor
      · intro h; simp at h
      · intro h; exact absurd h hnc

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def LPost (PT : List TrulySubcubicAPSP.Instr) (W : ℕ) (O : IntegerQuery → IntegerAnswer)
    (G : IntegerInput) (r i : ℕ) (T : ℕ → ℕ) (K f d : ℕ) (S : Finset ℕ) (c0 : ℕ × List ℕ) (B : ISt)
    (tr : List IntegerQuery) (B' : ISt) : Prop :=
  tr = (stageGo O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) f d S).trace ∧
  KeepX B B' ∧ Fresh B' ∧ DZ B' ∧ (∀ j < fpOf B, B'.e j = B.e j) ∧
  fpOf B' ≤ fpOf B + K * sParts T (msz (prepG G r))
    (stageGo O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) f d S) ∧
  IncAt B' (bestOf c0 (stageGo O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) f d S).cands) ∧
  (∀ j, G.n ≤ j → B'.a aA j = B.a aA j)

theorem sps_ar_loop (K a b t1 t2 : ℕ) (ha : 1 ≤ a) (h1 : t1 ≤ (K + 1000) * a)
    (h2 : t2 ≤ (K + 1005) * b + 5) : t1 + 5 + t2 ≤ (K + 1005) * (a + b) + 5 := by
  have e : (K + 1005) * (a + b) = (K + 1000) * a + 5 * a + (K + 1005) * b := by ring
  rw [e]; omega

theorem sps_loop {PT : List TrulySubcubicAPSP.Instr} {bbp rootb test batch : HS}
    (h1 : BBPhaseSpec PT bbp) (h3 : RootSpec rootb) (h4 : TestSpec test) (h5 : BatchSpec batch)
    (tS : TestSound) {G : IntegerInput} {r i : ℕ} {T : ℕ → ℕ} (ctx : SCtx PT W O G r i T)
    (hwB : h1.choose_spec.choose ≤ W) (f : ℕ) :
    ∀ (d : ℕ) (S : Finset ℕ) (c0 : ℕ × List ℕ) (D : ISt), d ≤ f → SHyp G r i d S c0 D →
    ChenCapacityTerminals.Exact.SPI.InR W (D.v sCL) → D.v sCL < 0 →
    (h1.choose_spec.choose * (fpOf D + (kB h1 h3 h4 h5 + 1005) * sParts T (msz (prepG G r))
      (stageGo O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) f d S) +
      G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4) →
    ValB W G (fpOf D + (kB h1 h3 h4 h5 + 1005) * sParts T (msz (prepG G r))
      (stageGo O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) f d S)) →
    XR W O (.loop sCL (body bbp rootb test batch)) D ((kB h1 h3 h4 h5 + 1005) * sParts T
      (msz (prepG G r)) (stageGo O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) f d S) + 5)
      (LPost PT W O G r i T (kB h1 h3 h4 h5 + 1005) f d S c0 D) := by
  have hW := ctx.hW
  induction f with
  | zero => intro d S c0 D hd hy; have := hy.d1; omega
  | succ f ih =>
    intro d S c0 D hd hy hR hlt hws hVB
    rw [sps_stageGo_succ] at hws hVB ⊢
    rw [sps_sParts_app] at hws hVB ⊢
    have hsP1 := sps_sP_ge O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S T
      (msz (prepG G r))
    generalize hsH : sParts T (msz (prepG G r))
      (stageHead O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) d S) = sH
      at hsP1 hws hVB ⊢
    generalize hsR : sParts T (msz (prepG G r))
      (if stCont O (prepG G r) r (2 ^ i) d S then
        stageGo O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) f (max 1 (d / 2))
          (S ∪ stJ (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r).n r d S) else SOut.nil) = sR
      at hws hVB ⊢
    have hK1 : (kB h1 h3 h4 h5 + 1000) * sH ≤ (kB h1 h3 h4 h5 + 1005) * (sH + sR) := by
      have : (kB h1 h3 h4 h5 + 1005) * (sH + sR) = (kB h1 h3 h4 h5 + 1000) * sH + 5 * sH +
          (kB h1 h3 h4 h5 + 1005) * sR := by ring
      omega
    have hb := sps_body h1 h3 h4 h5 tS ctx d S c0 D hy hwB
      (by rw [hsH]; exact sps_ws_mono hws (by omega)) (by rw [hsH]; exact sps_ValB_mono hVB (by omega))
    rw [hsH] at hb
    obtain ⟨t1, tr1, B1, E1, ht1, hB⟩ := hb
    obtain ⟨p1, p2, p3, p4, p5, p6, p7, p8, p9, p10, p11⟩ := hB
    rw [hsH] at p6
    unfold LPost
    rw [sps_stageGo_succ, sps_sParts_app, hsH]
    by_cases hc : stCont O (prepG G r) r (2 ^ i) d S
    · rw [if_pos hc] at hsR
      have hlt1 : B1.v sCL < 0 := p10.2 hc
      have hy1 := p11 hc
      have hgf : max 1 (d / 2) ≤ f := by
        have := hc.2.2; have := hy.d1
        rcases le_total 1 (d / 2) with h | h
        · rw [max_eq_right h]; omega
        · omega
      have hR' : (kB h1 h3 h4 h5 + 1000) * sH + (kB h1 h3 h4 h5 + 1005) * sR ≤
          (kB h1 h3 h4 h5 + 1005) * (sH + sR) := by
        have : (kB h1 h3 h4 h5 + 1005) * (sH + sR) = (kB h1 h3 h4 h5 + 1000) * sH + 5 * sH +
            (kB h1 h3 h4 h5 + 1005) * sR := by ring
        omega
      have hrun := ih (max 1 (d / 2)) _ _ B1 (by omega) hy1 p9 hlt1
        (by rw [hsR]; exact sps_ws_mono hws (by omega))
        (by rw [hsR]; exact sps_ValB_mono hVB (by omega))
      rw [hsR] at hrun
      obtain ⟨t2, tr2, B2, E2, ht2, q1, q2, q3, q4, q5, q6, q7, q8⟩ := hrun
      refine ⟨t1 + 5 + t2, tr1 ++ tr2, B2, spi_hloopT (by omega) hR hlt E1 E2,
        sps_ar_loop _ _ _ _ _ (by omega) ht1 ht2, ?_⟩
      rw [if_pos hc]
      rw [hsR]
      refine ⟨by rw [p1, q1]; rfl, sps_KeepX_trans p2 q2, q3, q4, fun j hj => ?_, ?_, ?_,
        fun j hj => by rw [q8 j hj, p8 j hj]⟩
      · rw [q5 j (lt_of_lt_of_le hj p2.1), p5 j hj]
      · rw [hsR] at q6; omega
      · rw [sps_app_cands, sps_bestOf_append]; exact q7
    · rw [if_neg hc] at hsR
      rw [sps_sParts_nil] at hsR
      subst hsR
      have hge : ¬ B1.v sCL < 0 := fun h => hc (p10.1 h)
      refine ⟨t1 + 5 + 5, tr1 ++ [], B1, spi_hloopT (by omega) hR hlt E1 (spi_hloopF p9 hge),
        sps_ar_loop _ _ 0 _ _ (by omega) ht1 (by omega), ?_⟩
      rw [if_neg hc, sps_app_nil, sps_sParts_nil]
      refine ⟨by rw [p1]; simp, p2, p3, p4, p5, ?_, p7, p8⟩
      have : (kB h1 h3 h4 h5 + 1000) * sH ≤ (kB h1 h3 h4 h5 + 1005) * (sH + 0) := by
        simpa using hK1
      omega

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem sps_ceilSqrt (n : ℕ) (hn : 1 ≤ n) : 1 ≤ ceilSqrt n ∧ ceilSqrt n ≤ n := by
  unfold ceilSqrt
  have h1 : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
  have h2 : Nat.sqrt n ≤ Nat.sqrt n * Nat.sqrt n := Nat.le_mul_self _
  split_ifs with h
  · refine ⟨?_, by omega⟩
    rcases Nat.eq_zero_or_pos (Nat.sqrt n) with h0 | h0
    · rw [h0] at h; omega
    · exact h0
  · omega

def preB (bbp probe : HS) : HS :=
  seqs [.aset aA gN gD, .setc sX 4, .aget gD aG sX, bbp, .setc sONE 1, hfor sI sC gN sONE convB,
    probe, .setc sCL (-1)]

theorem sps_pre {PT : List TrulySubcubicAPSP.Instr} {bbp probe : HS} (h1 : BBPhaseSpec PT bbp)
    (h2 : ProbeSpec probe) {G : IntegerInput} {r i : ℕ} {T : ℕ → ℕ} (ctx : SCtx PT W O G r i T)
    (c0 : ℕ × List ℕ) (A : ISt) (hGp : GpAt A G r) (hF : Fresh A) (hDZ : DZ A) (hI : IncAt A c0)
    (hc0 : c0.1 ≤ tcap G) (hL : A.v gL = 2 ^ i) (hwB : h1.choose_spec.choose ≤ W)
    (hws : (h1.choose_spec.choose * (fpOf A + G.n + G.arcs.length + T G.n + 2)) ^ 4 < 2 ^ (W - 4))
    (hVB : ValB W G (fpOf A + h1.choose * (msz (prepG G r) + 8) + h2.choose *
      ((listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).length + 1) *
      (msz (prepG G r) + 1))) :
    XR W O (preB bbp probe) A (30 + (cC 4 + (30 + (h1.choose * bbCost (T (ceilSqrt G.n))
      (msz (prepG G r)) + (cC 1 + ((G.n * 207 + 10) + (h2.choose *
      ((listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).length + 1) *
      (msz (prepG G r) + 1) + (cC (-1) + 0))))))))
      (fun tr A' => tr = (listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).map
        (probeQ (prepG G r) r) ∧ KeepX A A' ∧ Fresh A' ∧ DZ A' ∧ (∀ j < fpOf A, A'.e j = A.e j) ∧
      fpOf A' ≤ fpOf A + h1.choose * (msz (prepG G r) + 8) + h2.choose *
        ((listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).length + 1) *
        (msz (prepG G r) + 1) ∧
      IncAt A' (bestOf c0 ((listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).map
        (probeCand O (prepG G r) r))) ∧
      A'.v gD = (ceilSqrt G.n : ℕ) ∧ BitsAt A' aA G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n)) ∧
      A'.a aA G.n = A.v gD ∧ A'.v sCL = -1) := by
  have hW := ctx.hW
  have hwn : Win W G.n := sps_ValB_win hVB G.n (by omega)
  have hd0 := sps_ceilSqrt G.n (by have := ctx.hr; omega)
  unfold preB
  refine XR.seqs_cons0 (spi_aset aA gN gD A (by rw [hGp.hn]; positivity)
    (by rw [hGp.hn]; simpa using hwn)) (fun A1 h => ?_); subst h
  refine XR.seqs_cons0 (spi_setc sX 4 _) (fun A2 h => ?_); subst h
  refine XR.seqs_cons0 (spi_aget gD aG sX _ (by simp)
    (by simpa using sps_win_mono (sps_ValB_win7 hVB) (by norm_num : 4 ≤ 7))) (fun A3 h => ?_); subst h

  have my3 : MyFr A (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).setv gD
      (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).a aG
        (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).v sX).toNat)) := by
    refine ⟨rfl, fun t ht _ => ?_, fun x hx hxd => ?_⟩
    · funext l; simp [ht]
    · have : x ≠ sX := by intro h; subst h; revert hx; decide
      simp [hxd, this]
  have hd3 : (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).setv gD
      (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).a aG
        (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).v sX).toNat)).v gD = (ceilSqrt G.n : ℕ) := by
    have := hGp.hd0
    simp only [sD0] at this
    simp [this, show aG ≠ aA by decide]
  have ha3 : (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).setv gD
      (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).a aG
        (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).v sX).toNat)).a aA G.n = A.v gD := by
    simp [hGp.hn]
  generalize (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).setv gD
      (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).a aG
        (((A.seta aA (A.v gN).toNat (A.v gD)).setv sX 4).v sX).toNat)) = A3 at my3 hd3 ha3 ⊢
  have hfp3 := sps_MyFr_fp my3
  have hGp3 := sps_MyFr_GpAt my3 hGp
  have hL3 : A3.v gL = 2 ^ i := by rw [my3.2.2 gL (by decide) (by decide), hL]

  refine XR.seqs_cons0 (sps_bbcall h1 ctx (ceilSqrt G.n) A3 hGp3 (sps_MyFr_Fresh my3 hF)
    (sps_DZ_of_KeepX (sps_MyFr_KeepX my3) hDZ) hL3 hd3 hd0.1 hd0.2 hwB (by rw [hfp3]; exact hws)
    (sps_ValB_mono hVB (by rw [hfp3]; omega))) (fun A4 h4 => ?_)
  obtain ⟨pk4, k4, fp4, a4, inr4, mem4⟩ := h4

  refine XR.seqs_cons0 (spi_setc sONE 1 _) (fun A5 h => ?_); subst h
  refine XR.seqs_cons0 (sps_L_conv hW G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n)) _
    (by simp [show gN ≠ sONE by decide, (sps_GpAt_of_Keep hGp3 k4).hn]) hwn (by simp)
    (fun k hk => by simpa using inr4 k hk) (fun k hk => by simpa using mem4 k hk)) (fun A6 h6 => ?_)
  obtain ⟨e6, a6, b6, n6, -, f6⟩ := h6
  have my6 : MyFr A4 A6 := sps_MyFr_of_scan (B' := A4.setv sONE 1) sps_convSc_lo rfl rfl
    (fun x hx => by
      have : x ≠ sONE := by intro h; subst h; revert hx; decide
      simp [this]) e6 (fun s hs _ => a6 s hs) f6
  have hd6 : A6.v gD = (ceilSqrt G.n : ℕ) := by
    rw [sps_SFr_hi f6 sps_convSc_lo gD (by decide)]
    simp [show gD ≠ sONE by decide, k4.2.2.2.2.2.2.1, hd3]
  have hfp6 : fpOf A6 = fpOf A4 := sps_MyFr_fp my6
  have hGp6 := sps_MyFr_GpAt my6 (sps_GpAt_of_Keep hGp3 k4)
  have hF6 := sps_MyFr_Fresh my6 pk4.2.1
  have hI6 : IncAt A6 c0 := sps_MyFr_IncAt my6 (sps_PhK_IncAt pk4 (sps_MyFr_IncAt my3 hI))
  have hsub : tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n) ⊆ Finset.range G.n \ {r} := by
    intro v hv
    have h1v := sps_tfOf_sub hv
    simp only [Finset.mem_sdiff, Finset.mem_singleton]
    exact ⟨h1v, fun h => ctx.hrT _ hd0.1 hd0.2 (h ▸ hv)⟩
  have hmem6 : MemAt A6 aTF G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n)) := fun v hv => by
    rw [a6 aTF (by decide)]; simpa using mem4 v hv
  have hinr6 : ∀ v < G.n, ChenCapacityTerminals.Exact.SPI.InR W (A6.a aTF v) := fun v hv => by
    rw [a6 aTF (by decide)]; simpa using inr4 v hv

  refine XR.seqs_cons (h2.choose_spec W O G r _ c0 A6 ctx.hv ctx.hr ctx.hO ctx.hreach hGp6 hF6 hI6
    hc0 hsub hmem6 hinr6 (sps_ValB_mono hVB (by rw [hfp6]; omega))) (fun tr7 A7 h7 => ?_)
  obtain ⟨t7, k7, f7, fp7, e7, a7, i7⟩ := h7
  refine XR.seqs_cons0 (spi_setc sCL (-1) _) (fun A8 h => ?_); subst h
  have my8 : MyFr A7 (A7.setv sCL (-1)) := ⟨rfl, fun _ _ _ => rfl, fun x hx _ => by
    have : x ≠ sCL := by intro h; subst h; revert hx; decide
    simp [this]⟩
  refine XR.skip' ⟨by simp [t7], ?_, sps_MyFr_Fresh my8 f7, ?_, fun j hj => ?_, ?_,
    sps_MyFr_IncAt my8 i7, ?_, fun v hv => ?_, ?_, by simp⟩
  · exact sps_KeepX_trans (sps_MyFr_KeepX my3) (sps_KeepX_trans pk4.1 (sps_KeepX_trans
      (sps_MyFr_KeepX my6) (sps_KeepX_trans (sps_KeepX_of_Keep k7) (sps_MyFr_KeepX my8))))
  · exact sps_DZ_of_KeepX (sps_MyFr_KeepX my8) (sps_DZ_of_KeepX (sps_KeepX_of_Keep k7)
      (sps_DZ_of_KeepX (sps_MyFr_KeepX my6) (sps_DZ_of_KeepX pk4.1
        (sps_DZ_of_KeepX (sps_MyFr_KeepX my3) hDZ))))
  · have hj3 : j < fpOf A3 := by rw [hfp3]; exact hj
    have hj6 : j < fpOf A6 := by rw [hfp6]; exact lt_of_lt_of_le hj3 pk4.1.1
    simp only [ISt.setv_e]
    rw [e7 j hj6, my6.1, pk4.2.2.1 j hj3, my3.1]
  · rw [sps_MyFr_fp my8]; omega
  · simp only [ISt.setv_v, if_neg (show gD ≠ sCL by decide)]
    rw [k7.2.2.2.2.2.2.1, hd6]
  · simp only [ISt.setv_a]; rw [a7]; exact b6 v hv
  · simp only [ISt.setv_a]; rw [a7, n6 G.n le_rfl]; simp only [ISt.setv_a]; rw [a4, ha3]

end ChenCapacityTerminals.Exact.SP.SPS


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.SP.SPS

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SP
  ChenCapacityTerminals.Exact.SPI

def scaleProg (bbp probe rootb test batch : HS) : HS :=
  seqs [preB bbp probe, .loop sCL (body bbp rootb test batch), .aget gD aA gN]

theorem sps_flowVolume_probes (Gp : IntegerInput) (r : ℕ) (ps : List ℕ) :
    flowVolume (ps.map (probeQ Gp r)) = ps.length * msz Gp := by
  induction ps with
  | nil => simp [flowVolume]
  | cons p ps ih =>
    have : flowVolume ((p :: ps).map (probeQ Gp r)) = msz Gp + flowVolume (ps.map (probeQ Gp r)) := by
      simp [flowVolume, probeQ, msz]
    rw [this, ih]; simp; ring

theorem sps_bbCost_ge (T S : ℕ) : S + 8 ≤ bbCost T S := by
  unfold bbCost
  have : 1 ≤ (Nat.size (T + S + 8) + 2) ^ 2 := Nat.one_le_pow _ _ (by omega)
  calc S + 8 ≤ T + S + 8 := by omega
    _ = (T + S + 8) * 1 := by ring
    _ ≤ _ := Nat.mul_le_mul_left _ this

theorem sps_ar_final (K c1 c2 M n l bb P St : ℕ) (hn : n ≤ M) (hM : M + 8 ≤ bb)
    (hP : P = l * M + l + (M + 1) + bb) (cpre : ℕ)
    (hc : cpre ≤ 200 + c1 * bb + n * 207 + c2 * (l + 1) * (M + 1)) :
    cpre + (K * St + 5 + (30 + 0)) ≤ (K + c1 + c2 + 1000) * (P + St + 1) ∧
    c1 * (M + 8) + c2 * (l + 1) * (M + 1) + K * St ≤ (K + c1 + c2 + 1000) * (P + St + 1) := by
  have a1 : c1 * bb ≤ c1 * P := Nat.mul_le_mul_left _ (by omega)
  have a1' : c1 * (M + 8) ≤ c1 * bb := Nat.mul_le_mul_left _ hM
  have e2 : c2 * (l + 1) * (M + 1) = c2 * (l * M + l + (M + 1)) := by ring
  have a2 : c2 * (l * M + l + (M + 1)) ≤ c2 * P := Nat.mul_le_mul_left _ (by omega)
  have e : (K + c1 + c2 + 1000) * (P + St + 1) =
      K * St + K * P + K + c1 * P + c1 * St + c1 + c2 * P + c2 * St + c2 + 1000 * P +
        1000 * St + 1000 := by ring
  rw [e]; constructor <;> omega

theorem sps_final (PT : List TrulySubcubicAPSP.Instr) (bbp probe rootb test batch : HS)
    (h1 : BBPhaseSpec PT bbp) (h2 : ProbeSpec probe) (h3 : RootSpec rootb) (h4 : TestSpec test)
    (h5 : BatchSpec batch) (tS : TestSound) (hPC : PrepCorrect) :
    ScaleSpec PT (scaleProg bbp probe rootb test batch) := by
  refine ⟨kB h1 h3 h4 h5 + 1005 + h1.choose + h2.choose + 1000,
    max h1.choose_spec.choose 2, ?_⟩
  intro W O G r i T c0 A hv hr hO hreach hGp hF hDZ hI hc0 hL hi hT hwB hbb hNR hws hVB
  have hW : 2 ≤ W := le_trans (le_max_right _ _) hwB
  have hwB1 : h1.choose_spec.choose ≤ W := le_trans (le_max_left _ _) hwB
  have ctx : SCtx PT W O G r i T := ⟨hv, hr, hO, hreach, hi, hT, hW, hbb,
    hNR, hPC G r hv hr hreach⟩
  have hd0 := sps_ceilSqrt G.n (by omega)
  have hscale : scaleOut O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) =
      SOut.app ⟨(listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).map (probeQ (prepG G r) r),
        (listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).map (probeCand O (prepG G r) r),
        1, [(2 ^ i, ceilSqrt G.n)]⟩
      (stageGo O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i) (G.n + 1) (ceilSqrt G.n)
        (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))) := rfl
  have hcost : scaleCost (scaleOut O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i)) T
      (msz (prepG G r)) =
      ((listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).length * msz (prepG G r) +
        (listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).length +
        (msz (prepG G r) + 1) + bbCost (T (ceilSqrt G.n)) (msz (prepG G r))) +
      sParts T (msz (prepG G r)) (stageGo O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r) r (2 ^ i)
        (G.n + 1) (ceilSqrt G.n) (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))) + 1 := by
    rw [sps_scaleCost, hscale, sps_sParts_app]
    congr 2
    simp only [sParts, sps_flowVolume_probes, List.length_map, List.map_cons, List.map_nil,
      List.sum_cons, List.sum_nil]
    ring
  rw [hcost] at hws hVB ⊢
  have hbbg := sps_bbCost_ge (T (ceilSqrt G.n)) (msz (prepG G r))
  have hnM : G.n ≤ msz (prepG G r) := Nat.le_add_right _ _
  generalize hPr : (listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).length *
      msz (prepG G r) + (listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).length +
      (msz (prepG G r) + 1) + bbCost (T (ceilSqrt G.n)) (msz (prepG G r)) = sPr
    at hws hVB ⊢
  generalize hSt : sParts T (msz (prepG G r)) (stageGo O (tfOf PT W (prepG G r) r (2 ^ i)) (prepG G r)
    r (2 ^ i) (G.n + 1) (ceilSqrt G.n) (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))) = sSt
    at hws hVB ⊢
  have hc4 : cC 4 ≤ 20 := by decide
  have hcm : cC (-1) ≤ 20 := by decide
  have har := sps_ar_final (kB h1 h3 h4 h5 + 1005) h1.choose h2.choose (msz (prepG G r)) G.n
    (listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).length
    (bbCost (T (ceilSqrt G.n)) (msz (prepG G r))) sPr sSt hnM (by omega) hPr.symm
    (30 + (cC 4 + (30 + (h1.choose * bbCost (T (ceilSqrt G.n)) (msz (prepG G r)) + (cC 1 +
      ((G.n * 207 + 10) + (h2.choose *
      ((listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).length + 1) *
      (msz (prepG G r) + 1) + (cC (-1) + 0)))))))) (by simp only [cC_1]; omega)
  have eK : kB h1 h3 h4 h5 + 1005 + h1.choose + h2.choose + 1000 =
      kB h1 h3 h4 h5 + 1005 + h1.choose + h2.choose + 1000 := rfl
  refine XR.mono ?_ har.1 (fun _ _ h => h)
  unfold scaleProg

  refine XR.seqs_cons (sps_pre h1 h2 ctx c0 A hGp hF hDZ hI hc0 hL hwB1
    (sps_ws_le hws (le_max_left _ _) (by omega)) (sps_ValB_mono hVB (by omega))) (fun trP P hP => ?_)
  obtain ⟨tP, kP, fP, dzP, eP, fpP, iP, gP, bP, nP, cP⟩ := hP
  have hy : SHyp G r i (ceilSqrt G.n) (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))
      (bestOf c0 ((listOf G.n (tfOf PT W (prepG G r) r (2 ^ i) (ceilSqrt G.n))).map
        (probeCand O (prepG G r) r))) P :=
    ⟨sps_GpAt_of_KeepX hGp kP, fP, dzP, iP, (sps_bestOf_le c0 _).trans hc0,
      by rw [kP.2.2.2.2.2.1, hL], gP, hd0.1, hd0.2, bP⟩

  have hloop := sps_loop h1 h3 h4 h5 tS ctx hwB1 (G.n + 1) (ceilSqrt G.n) _ _ P (by omega) hy
    (by rw [cP]; exact spi_InR_neg_one) (by rw [cP]; norm_num)
    (sps_ws_le hws (le_max_left _ _) (by rw [hSt]; omega)) (sps_ValB_mono hVB (by rw [hSt]; omega))
  rw [hSt] at hloop
  refine XR.seqs_cons hloop (fun trQ Q hQ => ?_)
  obtain ⟨tQ, kQ, fQ, dzQ, eQ, fpQ, iQ, nQ⟩ := hQ
  rw [hSt] at fpQ
  have hnQ : Q.v gN = G.n := by rw [kQ.2.2.2.1, kP.2.2.2.1, hGp.hn]

  refine XR.seqs_cons0 (spi_aget gD aA gN Q (by rw [hnQ]; positivity)
    (by rw [hnQ]; simpa using sps_ValB_win hVB G.n (by omega))) (fun R h => ?_); subst h
  have myR : MyFr Q (Q.setv gD (Q.a aA (Q.v gN).toNat)) :=
    ⟨rfl, fun _ _ _ => rfl, fun x _ hxd => by simp [hxd]⟩
  have kAR := sps_KeepX_trans kP (sps_KeepX_trans kQ (sps_MyFr_KeepX myR))
  refine XR.skip' ⟨?_, sps_Keep_of_KeepX kAR ?_, sps_MyFr_Fresh myR fQ, ?_, fun j hj => ?_, ?_⟩
  · rw [tP, tQ, hscale, sps_app_trace]; simp
  · simp only [ISt.setv_v, if_pos rfl]
    rw [hnQ, Int.toNat_natCast, nQ G.n le_rfl, nP]; simp
  · rw [sps_MyFr_fp myR]; omega
  · simp only [ISt.setv_e]
    rw [eQ j (lt_of_lt_of_le hj kP.1), eP j hj]
  · rw [hscale, sps_app_cands, sps_bestOf_append]
    exact sps_MyFr_IncAt myR iQ

end ChenCapacityTerminals.Exact.SP.SPS


end


