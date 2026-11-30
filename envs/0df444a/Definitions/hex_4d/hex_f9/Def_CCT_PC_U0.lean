-- Prove2me | Definitions.hex_4d.hex_f9.Def_CCT_PC_U0
-- name    : CCT_PC_U0
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T11:56:06.132115+00:00
-- url     : https://prove2.me/theorems/4df94201-8ee0-508c-8d28-9f65387dd937
-- title:
--   Plain compilation of the flow-oracle reduction, support unit 0
-- statement:
--   Support unit 0 of the verified compilation of the rooted reduction into a plain word program, used to prove `compile_flow_oracle`: each oracle call is replaced by a nested run of a given fixed-pair flow program inside a dictionary-based virtual machine. It bundles the Lean modules `PCB1`, `PCB2`, `PCB3`, `PCD0`, `PCA_VMDefs`, `PCA_VM1` and others.
--
--   **Formalization Note** Each module is wrapped in its own `section`; the unit only re-exports verified Lean code.
-- source:
--   Chen, Deterministic directed minimum cut via capacity-selected terminals (mission resource ref/665), Section 1 (Theorem 1.1: each oracle call replaced by a fixed-pair flow algorithm) and Section 4; verified plain-program implementation.

import Definitions.hex_1f.hex_e6.Def_CCT_SPC_U26

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SP.PCB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SPI
  TrulySubcubicAPSP ChenCapacityTerminals.Exact.SP.SPV

def pcbOB : Fin NV := 20

def pcb_pre : List HS := [ .setc lONE 1, .sub lV bQB lONE, .eset lV pcbOB ]

def pcb_body : HS :=
  seqs [ .mov dKEY lI, dget I0, .eset lU dVAL, .add lI lI lONE, .add lU lU lONE, .add lC lC lONE ]

def pcb_ext : List HS :=
  [ .setc lONE 1, .setc lT 3, .sub lV vQB lT, .eget lU lV, .setc lC 0, .eset lV lC,
    .sub lC lC wN, .mov lI wL, .loop lC pcb_body ]

def bbCallE (PT : List TrulySubcubicAPSP.Instr) : HS :=
  seqs [ seqs pcb_pre, seqs spv_pre, spv_load, seqs (spv_run PT), seqs pcb_ext, seqs spv_post ]

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

def PFrame (A A' : St W) : Prop :=
  (∀ x : Fin NV, 32 ≤ x.val → A'.v x = A.v x) ∧ A'.v I1.kv = A.v I1.kv ∧
  (∀ t : Fin NA, 8 ≤ t.val → A'.a t = A.a t)

theorem pcb_pf_refl (A : St W) : PFrame A A := ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem pcb_pf_trans {A B C : St W} (h1 : PFrame A B) (h2 : PFrame B C) : PFrame A C :=
  ⟨fun x hx => by rw [h2.1 x hx, h1.1 x hx], by rw [h2.2.1, h1.2.1],
    fun t ht => by rw [h2.2.2 t ht, h1.2.2 t ht]⟩

theorem pcb_pf_setv (A : St W) (y : Fin NV) (w : BitVec W) (hy : y.val < 32) (hk : y ≠ I1.kv) :
    PFrame A (A.setv y w) := by
  refine ⟨fun x hx => ?_, ?_, fun _ _ => rfl⟩
  · have : x ≠ y := fun e => by subst e; omega
    simp [this]
  · simp [Ne.symm hk]

theorem pcb_pf_sete (A : St W) (k : ℕ) (w : BitVec W) : PFrame A (A.sete k w) :=
  ⟨fun _ _ => rfl, rfl, fun _ _ => rfl⟩

theorem pcb_pf_dframe {A B : St W} (h : DFrame I0 A B) : PFrame A B := by
  refine ⟨fun x hx => h.1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide),
    h.1 _ (by decide) (by decide), fun t ht => h.2.1 t (fun hm => ?_)⟩
  have := wx_I0_lt t hm; omega

theorem pcb_sub_ofNat (a b : ℕ) (h : b ≤ a) :
    BitVec.ofNat W a - BitVec.ofInt W (b : ℤ) = BitVec.ofNat W (a - b) := by
  rw [BitVec.ofInt_natCast, show a = (a - b) + b by omega, BitVec.ofNat_add,
    show a - b + b - b = a - b by omega, add_sub_cancel_right]

def pcb_Inv (A1 : St W) (M : BitVec W → BitVec W) (N n L OB : ℕ) (k : ℕ) (B : St W) : Prop :=
  HV.DInv I0 B M N ∧ B.v lC = BitVec.ofInt W ((k : ℤ) - n) ∧ B.v lI = BitVec.ofNat W (L + k) ∧
  B.v lU = BitVec.ofNat W (OB + k) ∧ B.v lONE = 1 ∧
  (∀ v < k, B.e (OB + v) = M (BitVec.ofNat W (L + v))) ∧
  (∀ j, (j < OB ∨ OB + k ≤ j) → B.e j = A1.e j) ∧ PFrame A1 B

theorem pcb_loop (A1 : St W) (M : BitVec W → BitVec W) (N n L OB : ℕ)
    (hw4 : Win W (4 * N + 4)) (hwn : Win W n) (hOB : OB + n < 2 ^ (W - 1)) :
    ∀ A, pcb_Inv A1 M N n L OB 0 A →
      Runs O (.loop lC pcb_body) A (n * (cGet * (Nat.size N + 1) ^ 2 + 15 + 5) + 5)
        (pcb_Inv A1 M N n L OB n) := by
  have hW := wx_W hwn
  have hnlt := wx_win_lt hwn
  refine hloop_count' (O := O) lC pcb_body n (cGet * (Nat.size N + 1) ^ 2 + 15)
    (pcb_Inv A1 M N n L OB)
    (fun k B hk hB => by rw [hB.2.1]; exact wx_cnt_toInt hW hk hnlt) ?_
  intro k hk B hB
  obtain ⟨b0, b1, b2, b3, b4, b5, b6, b7⟩ := hB
  set B1 := B.setv dKEY (B.v lI) with hB1
  have d1 : HV.DInv I0 B1 M N := wx_dinv_congr b0 (by simp (config := { decide := true }) [hB1])
    (fun _ _ => rfl)
  obtain ⟨t2, B2, E2, ⟨d2, hval, hfr⟩, ht2⟩ := dget_spec W O I0 I0_good B1 M N d1 hw4
  have kp : ∀ x : Fin NV, 23 ≤ x.val → x ≠ I0.kv → x ≠ dKEY → B2.v x = B.v x := by
    intro x hx hx0 hxk; rw [hfr.1 x hx hx0]; simp [hB1, hxk]
  have u2 : B2.v lU = BitVec.ofNat W (OB + k) := by
    rw [kp lU (by decide) (by decide) (by decide), b3]
  have hu0 : 0 ≤ (B2.v lU).toInt := by rw [u2, wx_toInt_ofNat hW (by omega)]; omega
  have nU : B2.nat lU = OB + k := by unfold St.nat; rw [u2, wx_nat_ofNat hW (by omega)]
  have e2 : B2.e = B.e := by rw [hfr.2.2.1, hB1]; rfl
  set B3 := B2.sete (B2.nat lU) (B2.v dVAL) with hB3
  refine ⟨_, _, HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons E2 (HExec.seqs_cons
    (HExec.eset _ _ B2 hu0) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_cons
      (HExec.add _ _ _ _) (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))), ?_,
    by omega⟩
  have i2 : B2.v lI = BitVec.ofNat W (L + k) := by
    rw [kp lI (by decide) (by decide) (by decide), b2]
  have o2 : B2.v lONE = 1 := by rw [kp lONE (by decide) (by decide) (by decide), b4]
  have c2 : B2.v lC = BitVec.ofInt W ((k : ℤ) - n) := by
    rw [kp lC (by decide) (by decide) (by decide), b1]
  have v2 : B2.v dVAL = M (BitVec.ofNat W (L + k)) := by rw [hval]; simp [hB1, b2]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact wx_dinv_congr d2 (by simp (config := { decide := true }) only [hB3, St.setv_v,
      St.sete_v, if_true, if_false]) (fun _ _ => rfl)
  · simp (config := { decide := true }) only [hB3, St.setv_v, St.sete_v, if_true, if_false]
    rw [c2, o2, wx_cnt_step]
  · simp (config := { decide := true }) only [hB3, St.setv_v, St.sete_v, if_true, if_false]
    rw [i2, o2, wx_ofNat_succ]; rfl
  · simp (config := { decide := true }) only [hB3, St.setv_v, St.sete_v, if_true, if_false]
    rw [u2, o2, wx_ofNat_succ]; rfl
  · simp (config := { decide := true }) only [hB3, St.setv_v, St.sete_v, if_true, if_false]
    exact o2
  · intro v hv
    simp only [St.setv_e, hB3, St.sete_e, nU]
    by_cases hvk : v = k
    · subst hvk; rw [if_pos rfl, v2]
    · rw [if_neg (by omega), e2, b5 v (by omega)]
  · intro j hj
    simp only [St.setv_e, hB3, St.sete_e, nU]
    rw [if_neg (by omega), e2, b6 j (by omega)]
  · exact pcb_pf_trans (pcb_pf_trans (pcb_pf_trans (pcb_pf_trans (pcb_pf_trans (pcb_pf_trans
      (pcb_pf_trans b7 (pcb_pf_setv _ dKEY _ (by decide) (by decide))) (pcb_pf_dframe hfr))
      (pcb_pf_sete _ _ _)) (pcb_pf_setv _ lI _ (by decide) (by decide)))
      (pcb_pf_setv _ lU _ (by decide) (by decide)))
      (pcb_pf_setv _ lC _ (by decide) (by decide))) (pcb_pf_refl _)

end ChenCapacityTerminals.Exact.SP.PCB


end

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SP.PCB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SPI
  TrulySubcubicAPSP ChenCapacityTerminals.Exact.SP.SPV

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pcb_cC3 : cC 3 ≤ 10 := by decide

theorem pcb_ext_spec (A : St W) (M : BitVec W → BitVec W) (N n L OB QB : ℕ)
    (hD : HV.DInv I0 A M N) (hn : A.v wN = BitVec.ofNat W n) (hL : A.v wL = BitVec.ofNat W L)
    (hq : A.v vQB = BitVec.ofNat W (QB + 2)) (hob : A.e (QB - 1) = BitVec.ofNat W OB)
    (hOQ : OB + n + 1 ≤ QB) (hw4 : Win W (4 * N + 4)) (hwn : Win W n)
    (hQ : QB + 2 < 2 ^ (W - 1)) :
    Runs O (seqs pcb_ext) A (n * (cGet * (Nat.size N + 1) ^ 2 + 100) + 40)
      (fun A' => HV.DInv I0 A' M N ∧ (∀ v < n, A'.e (OB + v) = M (BitVec.ofNat W (L + v))) ∧
        (∀ j, (j < OB ∨ OB + n ≤ j) → A'.e j = if j = QB - 1 then 0 else A.e j) ∧
        PFrame A A') := by
  have hW := wx_W hwn
  set A1 := (A.setv lONE (BitVec.ofInt W 1)).setv lT (BitVec.ofInt W 3) with hA1
  set A2 := A1.setv lV (A1.v vQB - A1.v lT) with hA2
  have v2 : A2.v lV = BitVec.ofNat W (QB - 1) := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, if_true, if_false]
    rw [hq, show (3 : ℤ) = ((3 : ℕ) : ℤ) by rfl, pcb_sub_ofNat _ _ (by omega),
      show QB + 2 - 3 = QB - 1 by omega]
  have p0 : 0 ≤ (A2.v lV).toInt := by rw [v2, wx_toInt_ofNat hW (by omega)]; omega
  have pn : A2.nat lV = QB - 1 := by unfold St.nat; rw [v2, wx_nat_ofNat hW (by omega)]
  set A3 := A2.setv lU (A2.e (A2.nat lV)) with hA3
  set A4 := A3.setv lC (BitVec.ofInt W 0) with hA4
  have p0' : 0 ≤ (A4.v lV).toInt := by
    simp (config := { decide := true }) only [hA4, hA3, St.setv_v, if_true, if_false]; exact p0
  have pn' : A4.nat lV = QB - 1 := by
    unfold St.nat; simp (config := { decide := true }) only [hA4, hA3, St.setv_v, if_true, if_false]
    exact pn
  set A5 := A4.sete (A4.nat lV) (A4.v lC) with hA5
  set A6 := A5.setv lC (A5.v lC - A5.v wN) with hA6
  set A7 := A6.setv lI (A6.v wL) with hA7
  have he7 : ∀ j, A7.e j = if j = QB - 1 then 0 else A.e j := by
    intro j
    show (A4.sete (A4.nat lV) (A4.v lC)).e j = _
    rw [St.sete_e, pn']
    have c4 : A4.v lC = BitVec.ofInt W 0 := by simp [hA4]
    have e4 : A4.e = A.e := by simp [hA4, hA3, hA2, hA1]
    rw [c4, e4]; split_ifs <;> simp
  have hpf7 : PFrame A A7 :=
    pcb_pf_trans (pcb_pf_trans (pcb_pf_trans (pcb_pf_trans (pcb_pf_trans (pcb_pf_trans
      (pcb_pf_setv _ lONE _ (by decide) (by decide)) (pcb_pf_setv _ lT _ (by decide) (by decide)))
      (pcb_pf_setv _ lV _ (by decide) (by decide))) (pcb_pf_setv _ lU _ (by decide) (by decide)))
      (pcb_pf_setv _ lC _ (by decide) (by decide))) (pcb_pf_sete _ _ _))
      (pcb_pf_trans (pcb_pf_setv _ lC _ (by decide) (by decide))
        (pcb_pf_setv _ lI _ (by decide) (by decide)))
  have h0 : pcb_Inv A7 M N n L OB 0 A7 := by
    refine ⟨wx_dinv_congr hD ?_ (fun _ _ => rfl), ?_, ?_, ?_, ?_, fun v hv => absurd hv (by omega),
      fun _ _ => rfl, pcb_pf_refl _⟩
    · simp (config := { decide := true }) only [hA7, hA6, hA5, hA4, hA3, hA2, hA1, St.setv_v,
        St.sete_v, if_true, if_false]
    · simp (config := { decide := true }) only [hA7, hA6, hA5, hA4, hA3, hA2, hA1, St.setv_v,
        St.sete_v, if_true, if_false]
      rw [hn, wx_cnt0]
    · simp (config := { decide := true }) only [hA7, hA6, hA5, hA4, hA3, hA2, hA1, St.setv_v,
        St.sete_v, if_true, if_false]
      rw [hL]; rfl
    · have u3 : A3.v lU = BitVec.ofNat W OB := by
        show (A2.setv lU (A2.e (A2.nat lV))).v lU = _
        rw [St.setv_v, if_pos rfl, pn]; exact hob
      simp (config := { decide := true }) only [hA7, hA6, hA5, hA4, St.setv_v,
        St.sete_v, if_true, if_false]
      rw [u3]; rfl
    · simp (config := { decide := true }) only [hA7, hA6, hA5, hA4, hA3, hA2, hA1, St.setv_v,
        St.sete_v, if_true, if_false]
      simp
  obtain ⟨tl, A', El, hI, htl⟩ :=
    pcb_loop (O := O) A7 M N n L OB hw4 hwn (by omega) A7 h0
  refine ⟨_, A', HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.setc _ _ _)
    (HExec.seqs_cons (HExec.sub _ _ _ _) (HExec.seqs_cons (HExec.eget _ _ _ p0)
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.eset _ _ _ p0')
        (HExec.seqs_cons (HExec.sub _ _ _ _) (HExec.seqs_cons (HExec.mov _ _ _)
          (HExec.seqs_cons El (HExec.seqs_nil _))))))))),
    ⟨hI.1, hI.2.2.2.2.2.1, fun j hj => by rw [hI.2.2.2.2.2.2.1 j hj, he7 j],
      pcb_pf_trans hpf7 hI.2.2.2.2.2.2.2⟩, ?_⟩
  rw [cC_1, cC_0]
  have h3 := pcb_cC3
  have h2 := Nat.mul_le_mul_left n
    (show cGet * (Nat.size N + 1) ^ 2 + 15 + 5 ≤ cGet * (Nat.size N + 1) ^ 2 + 100 by omega)
  omega

end ChenCapacityTerminals.Exact.SP.PCB


end

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SP.PCB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SPI
  TrulySubcubicAPSP ChenCapacityTerminals.Exact.SP.SPV

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pcb_pre_run (hW : 1 ≤ W) (B : St W) (QB : ℕ) (h19 : B.v bQB = BitVec.ofNat W QB)
    (h1 : 1 ≤ QB) (hQB : QB < 2 ^ (W - 1)) :
    ∃ t B0, HExec O (seqs pcb_pre) B t [] B0 ∧
      (∀ x : Fin NV, x ≠ lONE → x ≠ lV → B0.v x = B.v x) ∧ B0.a = B.a ∧
      (∀ j, B0.e j = if j = QB - 1 then B.v pcbOB else B.e j) ∧ t ≤ 10 := by
  set Ba := B.setv lONE (BitVec.ofInt W 1) with hBa
  set Bb := Ba.setv lV (Ba.v bQB - Ba.v lONE) with hBb
  have vb : Bb.v lV = BitVec.ofNat W (QB - 1) := by
    simp (config := { decide := true }) only [hBb, hBa, St.setv_v, if_true, if_false]
    rw [h19]; exact pcb_sub_ofNat QB 1 h1
  have p0 : 0 ≤ (Bb.v lV).toInt := by rw [vb, wx_toInt_ofNat hW (by omega)]; omega
  have pn : Bb.nat lV = QB - 1 := by unfold St.nat; rw [vb, wx_nat_ofNat hW (by omega)]
  refine ⟨cC 1 + (1 + (1 + 0)), Bb.sete (Bb.nat lV) (Bb.v pcbOB),
    HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.sub _ _ _ _)
      (HExec.seqs_cons (HExec.eset _ _ _ p0) (HExec.seqs_nil _))), ?_, rfl, ?_, ?_⟩
  · intro x h1x h2x
    simp only [St.sete_v, hBb, hBa, St.setv_v, if_neg h1x, if_neg h2x]
  · intro j
    rw [St.sete_e, pn]
    simp (config := { decide := true }) only [hBb, hBa, St.setv_v, St.setv_e, if_true, if_false]
  · rw [cC_1]; omega

end ChenCapacityTerminals.Exact.SP.PCB


end

section
set_option autoImplicit false
set_option maxRecDepth 20000
set_option linter.unusedSimpArgs false

namespace ChenCapacityTerminals.Exact.SP.PCB

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HV ChenCapacityTerminals.Exact.SPI
  TrulySubcubicAPSP ChenCapacityTerminals.Exact.SP.SPV

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem pcd_bv (hW : 1 ≤ W) (PT : List Instr) (hP : ∀ ins ∈ spv_prog PT, InsGood W ins)
    (hlenP : (spv_prog PT).length < 2 ^ (W - 1))
    (B : St W) (w0 len n QB OB T time : ℕ) (ws : List ℤ) (out : ℤ → BitVec W)
    (h16 : B.v bW0 = BitVec.ofNat W w0) (h17 : B.v bLEN = BitVec.ofNat W len)
    (h18 : B.v bN = BitVec.ofNat W n) (h19 : B.v bQB = BitVec.ofNat W QB)
    (h20 : B.v pcbOB = BitVec.ofNat W OB)
    (hws : ws.length = len) (he : ∀ j < len, B.e (w0 + j) = BitVec.ofInt W (ws.getD j 0))
    (hwo : w0 + len ≤ OB) (hoq : OB + n + 1 ≤ QB) (hq1 : B.e (QB - 1) = 0)
    (hz : ∀ j, QB ≤ j → B.e j = 0) (hn : n ≤ len + T)
    (hc0 : ∀ i, B.a I0.oc i = 0) (hc1 : ∀ i, B.a I1.oc i = 0)
    (hrun : WordRun (spv_prog PT) O 0 (loadWords W ws) time [] out) (htime : time ≤ T)
    (hB : VBound W (len + T) (QB + 2)) :
    ∃ t B', HExec O (bbCallE PT) B t [] B' ∧
      (∀ v < n, B'.e (OB + v) = out ((len + v : ℕ) : ℤ)) ∧
      (∀ j, (j < OB ∨ OB + n ≤ j) → B'.e j = B.e j) ∧
      (∀ x : Fin NV, 56 ≤ x.val → B'.v x = B.v x) ∧
      (∀ t : Fin NA, 16 ≤ t.val → B'.a t = B.a t) ∧ (∀ i, B'.a I0.oc i = 0) ∧
      (∀ i, B'.a I1.oc i = 0) ∧
      t ≤ (3 * (len + T) + 10) * ((KP (spv_prog PT) + 100000) * (Nat.size (len + T) + 2) ^ 2) := by
  set Nmax := len + T with hNmax
  have hwin : Win W (8 * Nmax + 8) := hB.1
  have h31 : 2 ^ (W - 3) ≤ 2 ^ (W - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hQB : QB + 2 < 2 ^ (W - 1) := by have := hB.2; omega
  have hbig : 32 * (8 * Nmax + 8) + 132 ≤ 2 ^ (W - 1) := by
    have h : 100 + 32 * (8 * Nmax + 8) + 32 ≤ 2 ^ (W - 1) := hwin
    linarith
  have hlen : len < 2 ^ (W - 1) := by omega

  obtain ⟨t0, B0, E0, v0, a0, e0, ht0⟩ := pcb_pre_run (O := O) hW B QB h19 (by omega) (by omega)
  have ne1 : ∀ x : Fin NV, 32 ≤ x.val → x ≠ lONE := fun x hx e => by
    rw [e] at hx; revert hx; decide
  have ne2 : ∀ x : Fin NV, 32 ≤ x.val → x ≠ lV := fun x hx e => by
    rw [e] at hx; revert hx; decide
  have kb0 : ∀ x : Fin NV, 32 ≤ x.val → B0.v x = B.v x := fun x hx => v0 x (ne1 x hx) (ne2 x hx)

  obtain ⟨t1, B1, E1, d0, d1, o1, i1, s1, c1, q1, n1, L1, v1, a1, e1, ht1⟩ :=
    spv_pre_run (O := O) hW B0 w0 len n QB (by rw [v0 _ (by decide) (by decide)]; exact h16)
      (by rw [v0 _ (by decide) (by decide)]; exact h17)
      (by rw [v0 _ (by decide) (by decide)]; exact h18)
      (by rw [v0 _ (by decide) (by decide)]; exact h19) hQB hlen (win_mono (by omega) hwin)
      (fun i => by rw [a0]; exact hc0 i) (fun i => by rw [a0]; exact hc1 i)
  have eB1 : ∀ j, j ≠ QB → j ≠ QB + 1 → j ≠ QB - 1 → B1.e j = B.e j := by
    intro j h1 h2 h3; rw [e1, if_neg h2, if_neg h1, e0, if_neg h3]

  have he1 : ∀ j < len, B1.e (w0 + j) = BitVec.ofInt W (ws.getD j 0) := by
    intro j hj; rw [eB1 _ (by omega) (by omega) (by omega)]; exact he j hj
  obtain ⟨t2, B2, N, E2, ⟨dL, hNL, -, -, -, -, wf⟩, ht2⟩ :=
    spv_load_run (O := O) hW ws w0 len B1 (win_mono (by omega) hwin) (by omega) he1 B1
      ⟨by rw [wl_loadmap_zero]; exact d0, le_refl _, o1, i1, s1, c1,
        ⟨fun _ _ => rfl, rfl, fun _ _ => rfl, rfl⟩⟩
  have d1' : ChenCapacityTerminals.Exact.HV.DInv I1 B2 (fun _ => 0) 0 :=
    vm_dinv_congr d1 wf.2.1 (fun t ht => wf.2.2.1 t (I1_arrs_ge t ht))

  set B3 := ((B2.setv vPC (BitVec.ofInt W 0)).setv vRUN (BitVec.ofInt W (-1))).setv
    ChenCapacityTerminals.Exact.HV.vONE (BitVec.ofInt W 1) with hB3
  have hq3 : B3.v vQB = BitVec.ofNat W (QB + 2) := by
    simp only [hB3, St.setv_v, show vQB ≠ ChenCapacityTerminals.Exact.HV.vONE by decide,
      show vQB ≠ vRUN by decide, show vQB ≠ vPC by decide, if_false]
    rw [wf.1 vQB (by decide), q1]
  have hqi : (B3.v vQB).toInt = ((QB + 2 : ℕ) : ℤ) := by rw [hq3, toInt_ofNat_small hW hQB]
  have hv3 : VRel B3 (loadWords W ws) 0 N 0 := by
    refine ⟨LoadMap false (spv_F W ws) len, fun _ => 0,
      vm_dinv_setv (vm_dinv_setv (vm_dinv_setv dL _ (by decide) _) _ (by decide) _) _ (by decide) _,
      vm_dinv_setv (vm_dinv_setv (vm_dinv_setv d1' _ (by decide) _) _ (by decide) _) _ (by decide) _,
      hmap_of hW false (spv_F W ws) len ws hws hlen (fun i _ => spv_loadWord_F ws i),
      ?_, ?_, ?_, ?_, ?_⟩
    · simp [hB3, show vPC ≠ ChenCapacityTerminals.Exact.HV.vONE by decide, show vPC ≠ vRUN by decide]
    · simp [hB3, show vRUN ≠ ChenCapacityTerminals.Exact.HV.vONE by decide]
    · simp [hB3]
    · rw [hqi]; omega
    · intro j hj
      rw [hqi] at hj
      simp only [hB3, St.setv_e]; rw [wf.2.2.2, eB1 _ (by omega) (by omega) (by omega)]
      exact hz j (by omega)
  obtain ⟨t3, B4, N0', N1', E3, hout, hf3, hN0, -, hNs, ht3⟩ :=
    vm_run (O := O) hW (spv_prog PT) hP hlenP Nmax (QB + 2) hB 0 _ time [] out hrun B3 N 0 hv3
      (by rw [hqi]; omega) (by omega)
  obtain ⟨M0', M1', g0, g1, gm, -, -, -⟩ := hout
  have hv4 : ∀ x : Fin NV, 56 ≤ x.val → B4.v x = B1.v x := by
    intro x hx
    have n1' : x ≠ ChenCapacityTerminals.Exact.HV.vONE := fun e => by rw [e] at hx; revert hx; decide
    have n2 : x ≠ vRUN := fun e => by rw [e] at hx; revert hx; decide
    have n3 : x ≠ vPC := fun e => by rw [e] at hx; revert hx; decide
    rw [hf3.1 x hx]
    simp only [hB3, St.setv_v, if_neg n1', if_neg n2, if_neg n3]
    exact wf.1 x (by omega)
  have he4 : B4.e = B1.e := by
    rw [hf3.2.2.1, hB3]; simp only [St.setv_e]; exact wf.2.2.2

  have hN4 : B4.v wN = BitVec.ofNat W n := by rw [hv4 wN (by decide), n1]
  have hL4 : B4.v wL = BitVec.ofNat W len := by rw [hv4 wL (by decide), L1]
  have hq4 : B4.v vQB = BitVec.ofNat W (QB + 2) := by rw [hf3.2.2.2, hq3]
  have hob4 : B4.e (QB - 1) = BitVec.ofNat W OB := by
    rw [he4, e1, if_neg (by omega), if_neg (by omega), e0, if_pos rfl, h20]
  obtain ⟨t4, B5, E4, ⟨k0, ko, ke, pf⟩, ht4⟩ :=
    pcb_ext_spec (O := O) B4 M0' N0' n len OB QB g0 hN4 hL4 hq4 hob4 hoq
      (win_mono (by omega) hwin) (win_mono (by omega) hwin) hQB
  have g1' : ChenCapacityTerminals.Exact.HV.DInv I1 B5 M1' N1' :=
    vm_dinv_congr g1 pf.2.1 (fun t ht => pf.2.2 t (I1_arrs_ge t ht))
  have hq5 : B5.v vQB = BitVec.ofNat W (QB + 2) := by rw [pf.1 vQB (by decide), hq4]
  have hsz : ∀ k, k ≤ Nmax → Win W (Nat.size k + 4) := fun k hk =>
    win_mono (by have := Nat.size_le_size hk; have : Nat.size Nmax ≤ Nmax :=
      Nat.size_le.mpr Nat.lt_two_pow_self; omega) hwin

  obtain ⟨t5, B6, E5, n6, l6, v6, a6, e6, z0, z1, ht5⟩ :=
    spv_post_run (O := O) hW B5 QB N0' N1' M0' M1' hq5 hQB k0 g1' (hsz N0' (by omega))
      (hsz N1' (by omega))
  have he5 : ∀ j, (j < OB ∨ OB + n ≤ j) → B5.e j = if j = QB - 1 then 0 else B1.e j := by
    intro j hj; rw [ke j hj, he4]
  have eQ : B5.e QB = B.v wN := by
    rw [he5 QB (by omega), if_neg (by omega), e1, if_neg (by omega), if_pos rfl,
      kb0 wN (by decide)]
  have eQ1 : B5.e (QB + 1) = B.v wL := by
    rw [he5 (QB + 1) (by omega), if_neg (by omega), e1, if_pos rfl, kb0 wL (by decide)]
  have ER : HExec O (seqs (spv_run PT)) B2 (cC 0 + (cC (-1) + (cC 1 + (t3 + 0)))) [] B4 :=
    HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons (HExec.setc _ _ _)
      (HExec.seqs_cons (HExec.setc _ _ _) (HExec.seqs_cons E3 (HExec.seqs_nil _))))
  refine ⟨t0 + (t1 + (t2 + ((cC 0 + (cC (-1) + (cC 1 + (t3 + 0)))) + (t4 + (t5 + 0))))), B6,
    HExec.seqs_cons E0 (HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons ER
      (HExec.seqs_cons E4 (HExec.seqs_cons E5 (HExec.seqs_nil _)))))), ?_, ?_, ?_, ?_, z0, z1, ?_⟩
  · intro v hv
    have hvL : len + v < 2 ^ (W - 1) := by omega
    rw [e6, if_neg (by omega), if_neg (by omega), ko v hv, gm, vmem_inR _ _ _ ⟨by
      have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
      push_cast; omega, by exact_mod_cast hvL⟩]
    congr 1
  · intro j hj
    rw [e6 j]
    split_ifs with h1 h2
    · exact (hz _ (by omega)).symm
    · exact (hz _ (by omega)).symm
    · rw [he5 j hj]
      split_ifs with h3
      · rw [h3]; exact hq1.symm
      · rw [e1, if_neg h1, if_neg h2, e0, if_neg h3]
  · intro x hx
    by_cases hxN : x = wN
    · subst hxN; rw [n6, eQ]
    by_cases hxL : x = wL
    · subst hxL; rw [l6, eQ1]
    rw [v6 x (by omega) hxN hxL, pf.1 x (by omega), hv4 x hx,
      v1 x (by omega) (fun e => by rw [e] at hx; revert hx; decide) hxN hxL, kb0 x (by omega)]
  · intro t ht
    rw [a6 t ht, pf.2.2 t (by omega), hf3.2.1 t ht]
    simp only [hB3, St.setv_a]; rw [wf.2.2.1 t (by omega), a1 t ht, a0]
  · have hcC := spv_cC
    set P := spv_prog PT
    set S := (Nat.size Nmax + 2) ^ 2 with hS
    set Q := (KP P + 100000) * S with hQdef
    have hQ : Q = KP P * S + 100000 * S := by rw [hQdef]; ring
    have hS1 : 1 ≤ S := Nat.one_le_pow _ _ (by omega)
    have hsz2 : ∀ k, k ≤ Nmax → Nat.size k + 1 ≤ S ∧ (Nat.size k + 1) ^ 2 ≤ S := by
      intro k hk
      have h1 := Nat.size_le_size hk
      have h2 : (Nat.size k + 1) ^ 2 ≤ S := Nat.pow_le_pow_left (by omega) 2
      refine ⟨?_, h2⟩
      have : Nat.size k + 1 ≤ (Nat.size k + 1) ^ 2 := Nat.le_self_pow (by norm_num) _
      omega
    obtain ⟨-, aL2⟩ := hsz2 len (by omega)
    obtain ⟨b1, b2⟩ := hsz2 N0' (by omega)
    obtain ⟨c1', -⟩ := hsz2 N1' (by omega)
    have hQb : 100000 * S ≤ Q := by rw [hQ]; omega
    have p1 : len * (spv_cost len + 5) ≤ len * Q := by
      apply Nat.mul_le_mul_left
      simp only [spv_cost, wl_G, cGet]
      omega
    have p3 : time * (KP P + cFlow * S) ≤ T * Q := by
      apply Nat.mul_le_mul htime; rw [hQ]; unfold cFlow; simp only [cGet]
      have hK : KP P ≤ KP P * S := Nat.le_mul_of_pos_right _ (by omega)
      generalize KP P * S = KS at *; omega
    have p4 : cIns * (isum N0' + isum N1') ≤ Nmax * Q := by
      have a := cIns_isum_le N0'
      have a' := cIns_isum_le N1'
      have b : N0' * (4000 * (Nat.size N0' + 1)) ≤ N0' * (4000 * S) :=
        Nat.mul_le_mul_left _ (by omega)
      have b' : N1' * (4000 * (Nat.size N1' + 1)) ≤ N1' * (4000 * S) :=
        Nat.mul_le_mul_left _ (by omega)
      have c : (N0' + N1') * (4000 * S) ≤ Nmax * Q :=
        Nat.mul_le_mul (by omega) (by omega)
      rw [Nat.add_mul] at c; rw [Nat.mul_add]; omega
    have p5 : n * (cGet * (Nat.size N0' + 1) ^ 2 + 100) ≤ Nmax * Q := by
      apply Nat.mul_le_mul (by omega); simp only [cGet]; omega
    have p6 : 100 + cRes * (Nat.size N0' + 1) + cRes * (Nat.size N1' + 1) ≤ Q := by
      simp only [cRes]; omega
    have hsum : (3 * Nmax + 10) * Q = len * Q + T * Q + Nmax * Q + Nmax * Q + 10 * Q := by
      rw [hNmax]; ring
    rw [hsum]
    have hi0 : isum 0 = 0 := rfl
    rw [hi0] at ht3
    generalize len * Q = LQ at *
    generalize T * Q = TQ at *
    generalize Nmax * Q = NQ at *
    generalize time * (KP P + cFlow * S) = T3 at *
    generalize cIns * (isum N0' + isum N1') = I3 at *
    generalize cIns * isum N = I1 at *
    generalize len * (spv_cost len + 5) = T2 at *
    generalize n * (cGet * (Nat.size N0' + 1) ^ 2 + 100) = T4 at *
    generalize 100 + cRes * (Nat.size N0' + 1) + cRes * (Nat.size N1' + 1) = T5 at *
    omega

end ChenCapacityTerminals.Exact.SP.PCB


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

def J0 : DI := ⟨28, 16, 17, 18, 19, 20, 21, 22, 23⟩
def J1 : DI := ⟨29, 24, 25, 26, 27, 28, 29, 30, 31⟩

theorem J0_good : J0.Good := by unfold DI.Good DI.arrs J0; decide
theorem J1_good : J1.Good := by unfold DI.Good DI.arrs J1; decide

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

def vPC  : Fin NV := 32
def vRUN : Fin NV := 33
def vDIS : Fin NV := 34
def vE   : Fin NV := 35
def vA   : Fin NV := 36
def vB   : Fin NV := 37
def vX   : Fin NV := 38
def vONE : Fin NV := 39
def vQB  : Fin NV := 40
def vBASE : Fin NV := 41
def vRB  : Fin NV := 42
def vCNT : Fin NV := 43
def vNN  : Fin NV := 44
def vOFF : Fin NV := 45
def vADR : Fin NV := 46
def vEP  : Fin NV := 47
def vAB  : Fin NV := 48
def vC   : Fin NV := 49
def vT   : Fin NV := 50
def vZ   : Fin NV := 51
def vF   : Fin NV := 52
def vG   : Fin NV := 53
def vH   : Fin NV := 54
def vK   : Fin NV := 55

def vget (key dst : Fin NV) : HS := seqs [.mov dKEY key, dget J0, .mov dst dVAL]

def vset (key val : Fin NV) : HS := seqs [.mov dKEY key, .mov dIN val, dset J0]

def vaddrS (base off : Fin NV) : HS :=
  seqs [ .add vADR base off,
         .setc vF 0,
         .ite base .skip (.ite vADR (.setc vF (-1)) .skip) ]

def vreadX (base off dst : Fin NV) : HS :=
  seqs [ vaddrS base off, .mov dKEY vADR,
         .ite vF (dget J1) (dget J0),
         .mov dst dVAL ]

def vwriteX (base off val : Fin NV) : HS :=
  seqs [ vaddrS base off, .mov dKEY vADR, .mov dIN val,
         .ite vF (dset J1) (dset J0) ]

def qword : HS :=
  seqs [ vreadX vBASE vOFF vX, .eset vEP vX, .add vEP vEP vONE, .add vOFF vOFF vONE ]

def flowBlock (req resp : ℤ) : HS :=
  seqs [ .setc vA req, vget vA vBASE,
         .setc vA resp, vget vA vRB,
         .mov vEP vQB, .setc vOFF 0,
         qword, qword, qword, qword,
         .add vT vQB vONE, .eget vCNT vT,
         .eget vNN vQB,
         .setc vC 0, .sub vC vC vCNT,
         .loop vC (seqs [ qword, qword, qword, .add vC vC vONE ]),
         .mov vAB vEP,
         .flow vQB vAB,

         .setc vOFF 0, .mov vEP vAB,
         .setc vC 0, .sub vC vC vCNT, .sub vC vC vNN,
         .loop vC (seqs [ .eget vX vEP, vwriteX vRB vOFF vX, .add vEP vEP vONE,
                          .add vOFF vOFF vONE, .add vC vC vONE ]),

         .setc vZ 0, .mov vT vQB, .sub vC vQB vEP,
         .loop vC (seqs [ .eset vT vZ, .add vT vT vONE, .add vC vC vONE ]),
         .add vPC vPC vONE ]

def block : WordInstruction → HS
  | .scalar (.one a) => seqs [.setc vA a, .setc vX 1, vset vA vX, .add vPC vPC vONE]
  | .scalar (.add a b c) => seqs [.setc vA b, vget vA vX, .setc vA c, vget vA vB,
      .add vX vX vB, .setc vA a, vset vA vX, .add vPC vPC vONE]
  | .scalar (.sub a b c) => seqs [.setc vA b, vget vA vX, .setc vA c, vget vA vB,
      .sub vX vX vB, .setc vA a, vset vA vX, .add vPC vPC vONE]
  | .scalar (.mul a b c) => seqs [.setc vA b, vget vA vX, .setc vA c, vget vA vB,
      .mul vX vX vB, .setc vA a, vset vA vX, .add vPC vPC vONE]
  | .scalar (.load a b) => seqs [.setc vA b, vget vA vB, vget vB vX,
      .setc vA a, vset vA vX, .add vPC vPC vONE]
  | .scalar (.store a b) => seqs [.setc vA a, vget vA vB, .setc vA b, vget vA vX,
      vset vB vX, .add vPC vPC vONE]
  | .scalar (.bltz a target) => seqs [.setc vA a, vget vA vX,
      .ite vX (.setc vPC target) (.add vPC vPC vONE)]
  | .scalar .accept => .setc vRUN 0
  | .scalar .reject => .skip
  | .flow req resp => flowBlock req resp

def chain : List WordInstruction → HS
  | [] => .skip
  | ins :: rest => .seq (.sub vE vDIS vONE) (.ite vE (block ins) (.seq (.mov vDIS vE) (chain rest)))

def vmLoop (P : WordProgram) : HS := .loop vRUN (.seq (.mov vDIS vPC) (chain P))

variable {W : ℕ}

def VMem (W : ℕ) (M0 M1 : BitVec W → BitVec W) (a : ℤ) : BitVec W :=
  if -2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1) then M0 (BitVec.ofInt W a)
  else if 2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1) + 2 ^ (W - 2) then M1 (BitVec.ofInt W a)
  else 0

def VRel (A : St W) (mP : ℤ → BitVec W) (pc N0 N1 : ℕ) : Prop :=
  ∃ M0 M1 : BitVec W → BitVec W,
    DInv J0 A M0 N0 ∧ DInv J1 A M1 N1 ∧ (∀ a, mP a = VMem W M0 M1 a) ∧
    A.v vPC = BitVec.ofNat W pc ∧ A.v vRUN = BitVec.ofInt W (-1) ∧ A.v vONE = 1 ∧
    0 ≤ (A.v vQB).toInt ∧ ∀ j, (A.v vQB).toInt.toNat ≤ j → A.e j = 0

def VFrame (A A' : St W) : Prop :=
  (∀ x : Fin NV, 56 ≤ x.val → A'.v x = A.v x) ∧
  (∀ t : Fin NA, t.val < 16 → A'.a t = A.a t) ∧ A'.e = A.e ∧ A'.v vQB = A.v vQB

def VBound (W N QB : ℕ) : Prop := Win W (8 * N + 8) ∧ QB + 8 * N + 8 < 2 ^ (W - 3)

def cFlow : ℕ := 4 * cGet + 1000

def FlowBlockSpec : Prop :=
  ∀ (W : ℕ) (O : IntegerQuery → IntegerAnswer) (req resp : ℤ),
    -2 ^ (W - 1) ≤ req → req < 2 ^ (W - 1) → -2 ^ (W - 1) ≤ resp → resp < 2 ^ (W - 1) →
    ∀ (A : St W) (mP : ℤ → BitVec W) (pc N0 N1 : ℕ), VRel A mP pc N0 N1 →
      (readQuery mP req).Valid →
      VBound W (N0 + N1 + (4 + 4 * (readQuery mP req).graph.arcs.length +
        2 * (readQuery mP req).graph.n)) (A.v vQB).toInt.toNat →
      ∃ N0' N1' t A', N0 ≤ N0' ∧ N1 ≤ N1' ∧
        N0' + N1' ≤ N0 + N1 + (4 + 4 * (readQuery mP req).graph.arcs.length +
          2 * (readQuery mP req).graph.n) ∧
        HExec O (flowBlock req resp) A t [readQuery mP req] A' ∧
        VRel A' (writeAnswer mP (mP resp).toInt (readQuery mP req) (O (readQuery mP req)))
          (pc + 1) N0' N1' ∧ VFrame A A' ∧
        t ≤ cC req + cC resp + cFlow * (4 + 4 * (readQuery mP req).graph.arcs.length +
          2 * (readQuery mP req).graph.n) *
          (Nat.size (N0 + N1 + (4 + 4 * (readQuery mP req).graph.arcs.length +
            2 * (readQuery mP req).graph.n)) + 2) ^ 2 +
          cIns * ((isum N0' - isum N0) + (isum N1' - isum N1))

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vm_dinvL_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    {L : ℕ → List (BitVec W × BitVec W)} (h : DInvL I A M N L)
    (hk : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) : DInvL I A' M N L := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have eoc := ha I.oc (by simp [DI.arrs])
  have epw := ha I.pw (by simp [DI.arrs])
  have elk := ha I.lk (by simp [DI.arrs])
  have elv := ha I.lv (by simp [DI.arrs])
  refine ⟨by rw [hk]; exact h1, fun i => by rw [eoc]; exact h2 i, fun i hi => by rw [epw]; exact h3 i hi,
    h4, h5, fun i j hj => by rw [elk, elv]; exact h6 i j hj, h7, h8, h9⟩

theorem vm_dinv_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    (h : DInv I A M N) (hk : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) :
    DInv I A' M N := by
  obtain ⟨L, hL⟩ := h; exact ⟨L, vm_dinvL_congr hL hk ha⟩

theorem vm_dinv_setv {I : DI} {A : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv I A M N)
    (x : Fin NV) (hx : x ≠ I.kv) (w : BitVec W) : DInv I (A.setv x w) M N :=
  vm_dinv_congr h (by simp [hx.symm]) (fun _ _ => rfl)

theorem J1_arrs_disj : ∀ t ∈ J1.arrs, t ∉ J0.arrs := by decide
theorem J0_arrs_disj : ∀ t ∈ J0.arrs, t ∉ J1.arrs := by decide
theorem J0_arrs_lt : ∀ t ∈ J0.arrs, 16 ≤ t.val ∧ t.val < 24 := by decide
theorem J1_arrs_lt : ∀ t ∈ J1.arrs, 16 ≤ t.val := by decide

theorem vm_dinv_other01 {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv J1 A M N)
    (hf : DFrame J0 A A') : DInv J1 A' M N :=
  vm_dinv_congr h (hf.1 _ (by decide) (by decide)) (fun t ht => hf.2.1 t (J1_arrs_disj t ht))

theorem vm_dinv_other10 {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv J0 A M N)
    (hf : DFrame J1 A A') : DInv J0 A' M N :=
  vm_dinv_congr h (hf.1 _ (by decide) (by decide)) (fun t ht => hf.2.1 t (J0_arrs_disj t ht))

theorem dinv_kv {I : DI} {A : St W} {M : BitVec W → BitVec W} {N : ℕ} (h : DInv I A M N) :
    A.v I.kv = BitVec.ofNat W (Nat.size N) := by
  obtain ⟨L, hL⟩ := h; exact hL.1

def InR (W : ℕ) (a : ℤ) : Prop := -2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1)

theorem toInt_ofInt_inR {a : ℤ} (hW : 1 ≤ W) (h : InR W a) : (BitVec.ofInt W a).toInt = a := by
  rw [BitVec.toInt_ofInt]
  obtain ⟨h1, h2⟩ := h
  have hp : ((2 ^ W : ℕ) : ℤ) = 2 * 2 ^ (W - 1) := by
    push_cast; rw [← pow_succ']; congr 1; omega
  apply Int.bmod_eq_of_le_mul_two <;> rw [hp] <;> omega

theorem ofInt_inj_inR {a b : ℤ} (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b)
    (h : BitVec.ofInt W a = BitVec.ofInt W b) : a = b := by
  rw [← toInt_ofInt_inR hW ha, ← toInt_ofInt_inR hW hb, h]

theorem inR_toInt (x : BitVec W) : InR W x.toInt := ⟨BitVec.le_toInt x, BitVec.toInt_lt⟩

theorem vmem_upd0 (hW : 1 ≤ W) (M0 M1 : BitVec W → BitVec W) (a : ℤ) (ha : InR W a)
    (v : BitVec W) :
    VMem W (Function.update M0 (BitVec.ofInt W a) v) M1 =
      fun x => if x = a then v else VMem W M0 M1 x := by
  funext x
  unfold VMem
  by_cases hx : -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1)
  · rw [if_pos hx, if_pos hx, Function.update_apply]
    by_cases hxa : x = a
    · subst hxa; simp
    · rw [if_neg (fun e => hxa (ofInt_inj_inR hW hx ha e)), if_neg hxa]
  · rw [if_neg hx, if_neg hx]
    have : x ≠ a := fun e => hx (e ▸ ha)
    rw [if_neg this]

theorem vmem_inR (M0 M1 : BitVec W → BitVec W) (a : ℤ) (ha : InR W a) :
    VMem W M0 M1 a = M0 (BitVec.ofInt W a) := by
  unfold VMem; obtain ⟨h1, h2⟩ := ha; rw [if_pos ⟨h1, h2⟩]

theorem vmem_word (M0 M1 : BitVec W → BitVec W) (x : BitVec W) :
    VMem W M0 M1 x.toInt = M0 x := by
  rw [vmem_inR _ _ _ (inR_toInt x), BitVec.ofInt_toInt]

def Keep (A A' : St W) (S : List (Fin NV)) : Prop :=
  (∀ x : Fin NV, 23 ≤ x.val → x ≠ J0.kv → x ∉ S → A'.v x = A.v x) ∧
  (∀ t : Fin NA, (t.val < 16 ∨ 24 ≤ t.val) → A'.a t = A.a t) ∧ A'.e = A.e

theorem vm_vget (key dst : Fin NV) (hkey : 23 ≤ key.val) (hdst : 30 ≤ dst.val)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h0 : DInv J0 A M0 N0) (h1 : DInv J1 A M1 N1) (hw : Win W (4 * N0 + 4)) :
    Runs O (vget key dst) A (cGet * (Nat.size N0 + 1) ^ 2 + 4) (fun A' =>
      DInv J0 A' M0 N0 ∧ DInv J1 A' M1 N1 ∧ A'.v dst = M0 (A.v key) ∧ Keep A A' [dst]) := by
  have hk0 : dKEY ≠ J0.kv := by decide
  have hk1 : dKEY ≠ J1.kv := by decide
  set A1 := A.setv dKEY (A.v key)
  have a0 : DInv J0 A1 M0 N0 := vm_dinv_setv h0 _ hk0 _
  have a1 : DInv J1 A1 M1 N1 := vm_dinv_setv h1 _ hk1 _
  obtain ⟨t2, A2, E2, ⟨b0, bv, bf, -, -⟩, ht2⟩ :=
    dget_specX_stub W O J0 J0_good A1 M0 N0 a0 hw
  have b1 : DInv J1 A2 M1 N1 := vm_dinv_other01 a1 bf
  have hdk0 : dst ≠ J0.kv := by intro e; rw [e] at hdst; revert hdst; decide
  have hdk1 : dst ≠ J1.kv := by intro e; rw [e] at hdst; revert hdst; decide
  refine ⟨2 + (t2 + (2 + 0)), A2.setv dst (A2.v dVAL),
    HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons E2 (HExec.seqs_cons (HExec.mov _ _ _)
      (HExec.seqs_nil _))),
    ⟨vm_dinv_setv b0 _ hdk0 _, vm_dinv_setv b1 _ hdk1 _, ?_, ?_, ?_, ?_⟩, by omega⟩
  · simp only [St.setv_v, if_pos rfl, bv, A1, dKEY]; simp
  · intro x hx hx0 hxs
    simp only [List.mem_singleton] at hxs
    simp only [St.setv_v, if_neg hxs]
    rw [bf.1 x hx hx0]
    simp only [A1, St.setv_v]
    rw [if_neg (by intro e; rw [e] at hx; revert hx; decide)]
  · intro t ht
    simp only [St.setv_a]
    rw [bf.2.1 t (fun hm => by have := J0_arrs_lt t hm; omega)]
    rfl
  · simp only [St.setv_e]; rw [bf.2.2.1]; rfl

theorem vm_vset (key val : Fin NV) (hkey : 23 ≤ key.val) (hval : 23 ≤ val.val)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h0 : DInv J0 A M0 N0) (h1 : DInv J1 A M1 N1) (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
    Runs O (vset key val) A (cGet * (Nat.size N0 + 1) ^ 2 + cIns * (isum N0' - isum N0) + 54)
      (fun A' => DInv J0 A' (Function.update M0 (A.v key) (A.v val)) N0' ∧ DInv J1 A' M1 N1 ∧
        Keep A A' []) := by
  have hk0 : dKEY ≠ J0.kv := by decide
  have hk1 : dKEY ≠ J1.kv := by decide
  have hi0 : dIN ≠ J0.kv := by decide
  have hi1 : dIN ≠ J1.kv := by decide
  set A1 := A.setv dKEY (A.v key)
  set A2 := A1.setv dIN (A1.v val)
  have a0 : DInv J0 A2 M0 N0 := vm_dinv_setv (vm_dinv_setv h0 _ hk0 _) _ hi0 _
  have a1 : DInv J1 A2 M1 N1 := vm_dinv_setv (vm_dinv_setv h1 _ hk1 _) _ hi1 _
  obtain ⟨N0', hN1, hN2, t3, A3, E3, ⟨b0, bf⟩, ht3⟩ :=
    dset_spec_stub W O J0 J0_good A2 M0 N0 a0 hw
  have hkv : A2.v dKEY = A.v key := by simp [A2, A1, dKEY, dIN]
  have hvk : val ≠ dKEY := by intro e; rw [e] at hval; revert hval; decide
  have hvv : A2.v dIN = A.v val := by simp [A2, A1, hvk]
  refine ⟨N0', hN1, hN2, 2 + (2 + (t3 + 0)), A3,
    HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons (HExec.mov _ _ _) (HExec.seqs_cons E3
      (HExec.seqs_nil _))),
    ⟨by rw [hkv, hvv] at b0; exact b0, vm_dinv_other01 a1 bf, ?_, ?_, ?_⟩, by omega⟩
  · intro x hx hx0 _
    rw [bf.1 x hx hx0]
    simp only [A2, A1, St.setv_v]
    rw [if_neg (by intro e; rw [e] at hx; revert hx; decide), if_neg (by intro e; rw [e] at hx; revert hx; decide)]
  · intro t ht
    rw [bf.2.1 t (fun hm => by have := J0_arrs_lt t hm; omega)]; rfl
  · rw [bf.2.2.1]; rfl

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem Keep.trans {A B C : St W} {S T : List (Fin NV)} (h1 : Keep A B S) (h2 : Keep B C T) :
    Keep A C (S ++ T) := by
  refine ⟨fun x hx hx0 hxs => ?_, fun t ht => by rw [h2.2.1 t ht, h1.2.1 t ht],
    by rw [h2.2.2, h1.2.2]⟩
  simp only [List.mem_append, not_or] at hxs
  rw [h2.1 x hx hx0 hxs.2, h1.1 x hx hx0 hxs.1]

theorem Keep.setv (A : St W) (x : Fin NV) (w : BitVec W) : Keep A (A.setv x w) [x] := by
  refine ⟨fun y _ _ hy => ?_, fun _ _ => rfl, rfl⟩
  simp only [List.mem_singleton] at hy; simp [hy]

theorem Keep.refl (A : St W) : Keep A A [] := ⟨fun _ _ _ _ => rfl, fun _ _ => rfl, rfl⟩

theorem vk_ne (x : Fin NV) (hx : 30 ≤ x.val) : x ≠ J0.kv ∧ x ≠ J1.kv := by
  constructor <;> (intro e; rw [e] at hx; revert hx; decide)

theorem VRel.dest {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1) :
    ∃ M0 M1 : BitVec W → BitVec W,
      DInv J0 A M0 N0 ∧ DInv J1 A M1 N1 ∧ (∀ a, mP a = VMem W M0 M1 a) := by
  obtain ⟨M0, M1, h0, h1, hm, -⟩ := h; exact ⟨M0, M1, h0, h1, hm⟩

theorem VRel.of_keep {A A' : St W} {mP mP' : ℤ → BitVec W} {pc pc' N0 N1 N0' N1' : ℕ}
    {L : List (Fin NV)} (h : VRel A mP pc N0 N1) (M0 M1 : BitVec W → BitVec W)
    (h0 : DInv J0 A' M0 N0') (h1 : DInv J1 A' M1 N1') (hm : ∀ a, mP' a = VMem W M0 M1 a)
    (hpc : A'.v vPC = BitVec.ofNat W pc') (hk : Keep A A' L)
    (hL : vRUN ∉ L ∧ vONE ∉ L ∧ vQB ∉ L) : VRel A' mP' pc' N0' N1' := by
  obtain ⟨-, -, -, -, -, -, hrun, hone, hqb, hz⟩ := h
  refine ⟨M0, M1, h0, h1, hm, hpc, ?_, ?_, ?_, ?_⟩
  · rw [hk.1 vRUN (by decide) (by decide) hL.1]; exact hrun
  · rw [hk.1 vONE (by decide) (by decide) hL.2.1]; exact hone
  · rw [hk.1 vQB (by decide) (by decide) hL.2.2]; exact hqb
  · intro j hj; rw [hk.1 vQB (by decide) (by decide) hL.2.2] at hj; rw [hk.2.2]; exact hz j hj

theorem VFrame.of_keep {A A' : St W} {L : List (Fin NV)} (hk : Keep A A' L)
    (hL : ∀ x ∈ L, x.val < 56) (hq : vQB ∉ L) : VFrame A A' := by
  refine ⟨fun x hx => hk.1 x (by omega) (vk_ne x (by omega)).1 (fun hm => by have := hL x hm; omega),
    fun t ht => hk.2.1 t (by omega), hk.2.2, hk.1 vQB (by decide) (by decide) hq⟩

theorem setc_keep (x : Fin NV) (hx : 30 ≤ x.val) (c : ℤ) {A : St W} {M0 M1 : BitVec W → BitVec W}
    {N0 N1 : ℕ} (h0 : DInv J0 A M0 N0) (h1 : DInv J1 A M1 N1) :
    Runs O (.setc x c) A (cC c) (fun A' => A' = A.setv x (BitVec.ofInt W c) ∧
      DInv J0 A' M0 N0 ∧ DInv J1 A' M1 N1 ∧ Keep A A' [x]) :=
  ⟨_, _, HExec.setc x c A, ⟨rfl, vm_dinv_setv h0 _ (vk_ne x hx).1 _,
    vm_dinv_setv h1 _ (vk_ne x hx).2 _, Keep.setv _ _ _⟩, le_rfl⟩

theorem pc_succ (pc : ℕ) : BitVec.ofNat W pc + 1 = BitVec.ofNat W (pc + 1) := by
  rw [show (1 : BitVec W) = BitVec.ofNat W 1 from rfl, ← BitVec.ofNat_add]

theorem vm_binop (a b c : ℤ) (op : HS) (f : BitVec W → BitVec W → BitVec W)
    (hop : ∀ A : St W, HExec O op A 1 [] (A.setv vX (f (A.v vX) (A.v vB))))
    (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b) (hc : InR W c)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA b, vget vA vX, .setc vA c, vget vA vB, op, .setc vA a, vset vA vX,
          .add vPC vPC vONE]) A
        (cC a + cC b + cC c + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = a then f (mP b) (mP c) else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) b h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vX (by decide) (by decide) a0 a1 hw4
  obtain ⟨t3, A3, E3, ⟨e3, c0, c1, k3⟩, ht3⟩ := setc_keep (O := O) vA (by decide) c b0 b1
  obtain ⟨t4, A4, E4, ⟨d0, d1, dx, k4⟩, ht4⟩ := vm_vget (O := O) vA vB (by decide) (by decide) c0 c1 hw4
  set A5 := A4.setv vX (f (A4.v vX) (A4.v vB)) with hA5
  have e0 : DInv J0 A5 M0 N0 := vm_dinv_setv d0 _ (by decide) _
  have f1' : DInv J1 A5 M1 N1 := vm_dinv_setv d1 _ (by decide) _
  obtain ⟨t6, A6, E6, ⟨e6, f0, f1, k6⟩, ht6⟩ := setc_keep (O := O) vA (by decide) a e0 f1'
  obtain ⟨N0', hN1, hN2, t7, A7, E7, ⟨g0, g1, k7⟩, ht7⟩ :=
    vm_vset (O := O) vA vX (by decide) (by decide) f0 f1 hw
  set A8 := A7.setv vPC (A7.v vPC + A7.v vONE) with hA8
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (t4 + (1 + (t6 + (t7 + (1 + 0))))))), A8,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_cons (hop A4) (HExec.seqs_cons E6 (HExec.seqs_cons E7
        (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))))), ?_, ?_⟩
  · have k5 : Keep A4 A5 [vX] := Keep.setv _ _ _
    have k7a := ((((((k1.trans k2).trans k3).trans k4).trans k5).trans k6).trans k7)
    have kall := k7a.trans (Keep.setv A7 vPC (A7.v vPC + A7.v vONE))
    have vX2 : A2.v vX = mP b := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ hb]
    have vX4 : A4.v vX = mP b := by
      rw [k4.1 vX (by decide) (by decide) (by decide), k3.1 vX (by decide) (by decide) (by decide), vX2]
    have vB4 : A4.v vB = mP c := by rw [dx, e3]; simp [hm, vmem_inR _ _ _ hc]
    have hpc : A8.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A7.v vPC = A.v vPC := k7a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A7.v vONE = A.v vONE := k7a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA8, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hA6 : A6.v vA = BitVec.ofInt W a := by rw [e6]; simp
    have hA6x : A6.v vX = f (mP b) (mP c) := by
      rw [e6]; simp [hA5, vX4, vB4, show vX ≠ vA by decide]
    rw [hA6, hA6x, vmem_upd0 hW _ _ _ ha]
    by_cases hx : x = a <;> simp [hx, hm]
  · omega

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vm_one (a : ℤ) (hW : 1 ≤ W) (ha : InR W a)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA a, .setc vX 1, vset vA vX, .add vPC vPC vONE]) A
        (cC a + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = a then 1 else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) a h0 h1
  obtain ⟨t2, A2, E2, ⟨e2, b0, b1, k2⟩, ht2⟩ := setc_keep (O := O) vX (by decide) 1 a0 a1
  obtain ⟨N0', hN1, hN2, t3, A3, E3, ⟨g0, g1, k3⟩, ht3⟩ :=
    vm_vset (O := O) vA vX (by decide) (by decide) b0 b1 hw
  set A4 := A3.setv vPC (A3.v vPC + A3.v vONE) with hA4
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (1 + 0))), A4,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3
      (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))), ?_, ?_⟩
  · have k3a := (k1.trans k2).trans k3
    have kall := k3a.trans (Keep.setv A3 vPC (A3.v vPC + A3.v vONE))
    have hpc : A4.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A3.v vPC = A.v vPC := k3a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A3.v vONE = A.v vONE := k3a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA4, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hA2 : A2.v vA = BitVec.ofInt W a := by
      rw [e2, e1]; simp [show vA ≠ vX by decide]
    have hA2x : A2.v vX = 1 := by rw [e2]; simp
    rw [hA2, hA2x, vmem_upd0 hW _ _ _ ha]
    by_cases hx : x = a <;> simp [hx, hm]
  · simp only [cC_1] at *; omega

theorem vm_load (a b : ℤ) (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA b, vget vA vB, vget vB vX, .setc vA a, vset vA vX,
          .add vPC vPC vONE]) A
        (cC a + cC b + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = a then mP (mP b).toInt else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) b h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vB (by decide) (by decide) a0 a1 hw4
  obtain ⟨t3, A3, E3, ⟨c0, c1, cx, k3⟩, ht3⟩ := vm_vget (O := O) vB vX (by decide) (by decide) b0 b1 hw4
  obtain ⟨t4, A4, E4, ⟨e4, d0, d1, k4⟩, ht4⟩ := setc_keep (O := O) vA (by decide) a c0 c1
  obtain ⟨N0', hN1, hN2, t5, A5, E5, ⟨g0, g1, k5⟩, ht5⟩ :=
    vm_vset (O := O) vA vX (by decide) (by decide) d0 d1 hw
  set A6 := A5.setv vPC (A5.v vPC + A5.v vONE) with hA6
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (t4 + (t5 + (1 + 0))))), A6,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_cons E5 (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))), ?_, ?_⟩
  · have k5a := (((k1.trans k2).trans k3).trans k4).trans k5
    have kall := k5a.trans (Keep.setv A5 vPC (A5.v vPC + A5.v vONE))
    have hpc : A6.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A5.v vPC = A.v vPC := k5a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A5.v vONE = A.v vONE := k5a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA6, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hB2 : A2.v vB = mP b := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ hb]
    have hX3 : A3.v vX = mP (mP b).toInt := by rw [cx, hB2, hm ((mP b).toInt), vmem_word]
    have hA4 : A4.v vA = BitVec.ofInt W a := by rw [e4]; simp
    have hA4x : A4.v vX = mP (mP b).toInt := by rw [e4]; simp [hX3, show vX ≠ vA by decide]
    rw [hA4, hA4x, vmem_upd0 hW _ _ _ ha]
    by_cases hx : x = a <;> simp [hx, hm]
  · omega

theorem vm_store (a b : ℤ) (hW : 1 ≤ W) (ha : InR W a) (hb : InR W b)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    ∃ N0', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧
      Runs O (seqs [.setc vA a, vget vA vB, .setc vA b, vget vA vX, vset vB vX,
          .add vPC vPC vONE]) A
        (cC a + cC b + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + cIns * (isum N0' - isum N0) + 100)
        (fun A' => VRel A' (fun x => if x = (mP a).toInt then mP b else mP x) (pc + 1) N0' N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) a h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vB (by decide) (by decide) a0 a1 hw4
  obtain ⟨t3, A3, E3, ⟨e3, c0, c1, k3⟩, ht3⟩ := setc_keep (O := O) vA (by decide) b b0 b1
  obtain ⟨t4, A4, E4, ⟨d0, d1, dx, k4⟩, ht4⟩ := vm_vget (O := O) vA vX (by decide) (by decide) c0 c1 hw4
  obtain ⟨N0', hN1, hN2, t5, A5, E5, ⟨g0, g1, k5⟩, ht5⟩ :=
    vm_vset (O := O) vB vX (by decide) (by decide) d0 d1 hw
  set A6 := A5.setv vPC (A5.v vPC + A5.v vONE) with hA6
  refine ⟨N0', hN1, hN2, t1 + (t2 + (t3 + (t4 + (t5 + (1 + 0))))), A6,
    HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons E3 (HExec.seqs_cons E4
      (HExec.seqs_cons E5 (HExec.seqs_cons (HExec.add _ _ _ _) (HExec.seqs_nil _)))))), ?_, ?_⟩
  · have k5a := (((k1.trans k2).trans k3).trans k4).trans k5
    have kall := k5a.trans (Keep.setv A5 vPC (A5.v vPC + A5.v vONE))
    have hpc : A6.v vPC = BitVec.ofNat W (pc + 1) := by
      have p7 : A5.v vPC = A.v vPC := k5a.1 vPC (by decide) (by decide) (by decide)
      have o7 : A5.v vONE = A.v vONE := k5a.1 vONE (by decide) (by decide) (by decide)
      obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := h
      simp only [hA6, St.setv_v, if_pos rfl, p7, o7, hp, ho, pc_succ, if_true]
    refine ⟨VRel.of_keep h _ _ g0 g1 ?_ hpc kall (by decide), VFrame.of_keep kall (by decide) (by decide)⟩
    intro x
    have hB2 : A2.v vB = mP a := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ ha]
    have hB4 : A4.v vB = mP a := by
      rw [k4.1 vB (by decide) (by decide) (by decide), k3.1 vB (by decide) (by decide) (by decide), hB2]
    have hX4 : A4.v vX = mP b := by rw [dx, e3]; simp [hm, vmem_inR _ _ _ hb]
    rw [hB4, hX4, show Function.update M0 (mP a) (mP b) =
      Function.update M0 (BitVec.ofInt W (mP a).toInt) (mP b) by simp, vmem_upd0 hW _ _ _ (inR_toInt _)]
    by_cases hx : x = (mP a).toInt <;> simp [hx, hm]
  · omega

theorem vm_bltz (a : ℤ) (target : ℕ) (hW : 1 ≤ W) (ha : InR W a)
    {A : St W} {mP : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A mP pc N0 N1)
    (hw : Win W (4 * N0 + 8)) :
    Runs O (seqs [.setc vA a, vget vA vX,
          .ite vX (.setc vPC (target : ℤ)) (.add vPC vPC vONE)]) A
        (cC a + cC (target : ℤ) + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + 100)
        (fun A' => VRel A' mP (if (mP a).toInt < 0 then target else pc + 1) N0 N1 ∧
          VFrame A A') := by
  obtain ⟨M0, M1, h0, h1, hm⟩ := h.dest
  have hw4 : Win W (4 * N0 + 4) := by unfold Win at hw ⊢; omega
  obtain ⟨t1, A1, E1, ⟨e1, a0, a1, k1⟩, ht1⟩ := setc_keep (O := O) vA (by decide) a h0 h1
  obtain ⟨t2, A2, E2, ⟨b0, b1, bx, k2⟩, ht2⟩ := vm_vget (O := O) vA vX (by decide) (by decide) a0 a1 hw4
  have hX2 : A2.v vX = mP a := by rw [bx, e1]; simp [hm, vmem_inR _ _ _ ha]
  have k2a := k1.trans k2
  have p2 : A2.v vPC = A.v vPC := k2a.1 vPC (by decide) (by decide) (by decide)
  have o2 : A2.v vONE = A.v vONE := k2a.1 vONE (by decide) (by decide) (by decide)
  obtain ⟨-, -, -, -, -, hp, -, ho, -⟩ := id h
  by_cases hneg : (mP a).toInt < 0
  · set A3 := A2.setv vPC (BitVec.ofInt W (target : ℤ)) with hA3
    have kall := k2a.trans (Keep.setv A2 vPC (BitVec.ofInt W (target : ℤ)))
    refine ⟨t1 + (t2 + ((cC (target : ℤ) + 1) + 0)), A3,
      HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons
        (HExec.iteT _ _ _ _ _ _ _ (by rw [hX2]; exact hneg) (HExec.setc _ _ _))
        (HExec.seqs_nil _))), ⟨?_, VFrame.of_keep kall (by decide) (by decide)⟩, by omega⟩
    rw [if_pos hneg]
    refine VRel.of_keep h _ _ (vm_dinv_setv b0 _ (by decide) _) (vm_dinv_setv b1 _ (by decide) _)
      hm ?_ kall (by decide)
    simp [hA3]
  · set A3 := A2.setv vPC (A2.v vPC + A2.v vONE) with hA3
    have kall := k2a.trans (Keep.setv A2 vPC (A2.v vPC + A2.v vONE))
    refine ⟨t1 + (t2 + ((1 + 5) + 0)), A3,
      HExec.seqs_cons E1 (HExec.seqs_cons E2 (HExec.seqs_cons
        (HExec.iteF _ _ _ _ _ _ _ (by rw [hX2]; exact hneg) (HExec.add _ _ _ _))
        (HExec.seqs_nil _))), ⟨?_, VFrame.of_keep kall (by decide) (by decide)⟩, by omega⟩
    rw [if_neg hneg]
    refine VRel.of_keep h _ _ (vm_dinv_setv b0 _ (by decide) _) (vm_dinv_setv b1 _ (by decide) _)
      hm ?_ kall (by decide)
    simp only [hA3, St.setv_v, if_pos rfl, p2, o2, hp, ho, pc_succ, if_true]

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem _root_.ChenCapacityTerminals.Exact.HV.HExec.pcaCast {s : HS} {A A' : St W} {t t' : ℕ} {tr tr' : List IntegerQuery}
    (h : HExec O s A t tr A') (ht : t = t') (htr : tr = tr') : HExec O s A t' tr' A' := by
  subst ht htr; exact h

def Same (A B : St W) : Prop := B.a = A.a ∧ B.e = A.e ∧ ∀ x, x ≠ vE → x ≠ vDIS → B.v x = A.v x

theorem Same.trans {A B C : St W} (h1 : Same A B) (h2 : Same B C) : Same A C :=
  ⟨by rw [h2.1, h1.1], by rw [h2.2.1, h1.2.1], fun x a b => by rw [h2.2.2 x a b, h1.2.2 x a b]⟩

theorem VRel.same {A B : St W} {m : ℤ → BitVec W} {pc N0 N1 : ℕ} (h : VRel A m pc N0 N1)
    (hs : Same A B) : VRel B m pc N0 N1 := by
  obtain ⟨M0, M1, h0, h1, hm, hp, hr, ho, hq, hz⟩ := h
  have hv := hs.2.2
  refine ⟨M0, M1, vm_dinv_congr h0 (hv _ (by decide) (by decide)) (fun t _ => by rw [hs.1]),
    vm_dinv_congr h1 (hv _ (by decide) (by decide)) (fun t _ => by rw [hs.1]), hm,
    by rw [hv _ (by decide) (by decide)]; exact hp, by rw [hv _ (by decide) (by decide)]; exact hr,
    by rw [hv _ (by decide) (by decide)]; exact ho, by rw [hv _ (by decide) (by decide)]; exact hq, ?_⟩
  intro j hj; rw [hv vQB (by decide) (by decide)] at hj; rw [hs.2.1]; exact hz j hj

theorem VFrame.same {A B : St W} (hs : Same A B) : VFrame A B :=
  ⟨fun x hx => hs.2.2 x (fun e => by rw [e] at hx; revert hx; decide)
      (fun e => by rw [e] at hx; revert hx; decide),
    fun t _ => by rw [hs.1], hs.2.1, hs.2.2 _ (by decide) (by decide)⟩

theorem VFrame.trans {A B C : St W} (h1 : VFrame A B) (h2 : VFrame B C) : VFrame A C :=
  ⟨fun x hx => by rw [h2.1 x hx, h1.1 x hx], fun t ht => by rw [h2.2.1 t ht, h1.2.1 t ht],
    by rw [h2.2.2.1, h1.2.2.1], by rw [h2.2.2.2, h1.2.2.2]⟩

theorem toInt_ofNat_small (hW : 1 ≤ W) {k : ℕ} (hk : k < 2 ^ (W - 1)) :
    (BitVec.ofNat W k).toInt = k := by
  rw [show BitVec.ofNat W k = BitVec.ofInt W (k : ℤ) by simp]
  exact toInt_ofInt_inR hW ⟨by have : (0 : ℤ) ≤ 2 ^ (W - 1) := by positivity
                               omega, by exact_mod_cast hk⟩

theorem toInt_m1 (hW : 1 ≤ W) : (BitVec.ofNat W 0 - 1 : BitVec W).toInt = -1 := by
  rw [show (BitVec.ofNat W 0 - 1 : BitVec W) = BitVec.ofInt W (-1) by
    rw [show (1 : BitVec W) = BitVec.ofInt W 1 by simp, show BitVec.ofNat W 0 = BitVec.ofInt W 0 by simp,
      sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]; rfl]
  exact toInt_ofInt_inR hW ⟨by
    have : (1 : ℤ) ≤ 2 ^ (W - 1) := one_le_pow₀ (by norm_num)
    omega, by have : (0 : ℤ) < 2 ^ (W - 1) := by positivity
              omega⟩

theorem chain_disp (hW : 1 ≤ W) : ∀ (L : List WordInstruction) (k : ℕ) (ins : WordInstruction),
    L[k]? = some ins → k < 2 ^ (W - 1) → ∀ A : St W, A.v vDIS = BitVec.ofNat W k → A.v vONE = 1 →
    ∃ B, Same A B ∧ ∀ t tr B', HExec O (block ins) B t tr B' →
      HExec O (chain L) A (t + 8 * k + 2) tr B'
  | [], k, ins, h, _, _, _, _ => by simp at h
  | i :: rest, 0, ins, h, _, A, hd, ho => by
    simp at h; subst h
    refine ⟨A.setv vE (A.v vDIS - A.v vONE), ⟨rfl, rfl, fun x hx _ => by simp [hx]⟩,
      fun t tr B' hB => ?_⟩
    have hneg : ((A.setv vE (A.v vDIS - A.v vONE)).v vE).toInt < 0 := by
      simp only [St.setv_v, if_true, hd, ho, toInt_m1 hW]; omega
    exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.sub _ _ _ _)
      (HExec.iteT _ _ _ _ _ _ _ hneg hB)).pcaCast (by omega) (by simp)
  | i :: rest, k + 1, ins, h, hk, A, hd, ho => by
    simp only [List.getElem?_cons_succ] at h
    have hE : A.v vDIS - A.v vONE = BitVec.ofNat W k := by
      rw [hd, ho, ← pc_succ, add_sub_cancel_right]
    set A1 := A.setv vE (A.v vDIS - A.v vONE) with hA1
    set A2 := A1.setv vDIS (A1.v vE) with hA2
    obtain ⟨B, hs, hB⟩ := chain_disp hW rest k ins h (by omega) A2
      (by simp [hA2, hA1, hE]) (by simp [hA2, hA1, ho, show vONE ≠ vDIS by decide,
        show vONE ≠ vE by decide])
    refine ⟨B, Same.trans (B := A2) ⟨rfl, rfl, fun x a b => by simp [hA2, hA1, a, b]⟩ hs,
      fun t tr B' hb => ?_⟩
    have hnn : ¬ (A1.v vE).toInt < 0 := by
      simp only [hA1, St.setv_v, if_true, hE, toInt_ofNat_small hW (show k < 2 ^ (W - 1) by omega)]
      omega
    exact (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.sub _ _ _ _) (HExec.iteF _ _ _ _ _ _ _ hnn
      (HExec.seq _ _ _ _ _ _ _ _ _ (HExec.mov _ _ _) (hB t tr B' hb)))).pcaCast
      (by ring) (by simp)

def insC : WordInstruction → ℕ
  | .scalar (.one a) => cC a
  | .scalar (.add a b c) => cC a + cC b + cC c
  | .scalar (.sub a b c) => cC a + cC b + cC c
  | .scalar (.mul a b c) => cC a + cC b + cC c
  | .scalar (.load a b) => cC a + cC b
  | .scalar (.store a b) => cC a + cC b
  | .scalar (.bltz a t) => cC a + cC (t : ℤ)
  | .scalar .accept => cC 0
  | .scalar .reject => 0
  | .flow r s => cC r + cC s

def InsGood (W : ℕ) : WordInstruction → Prop
  | .scalar (.one a) => InR W a
  | .scalar (.add a b c) => InR W a ∧ InR W b ∧ InR W c
  | .scalar (.sub a b c) => InR W a ∧ InR W b ∧ InR W c
  | .scalar (.mul a b c) => InR W a ∧ InR W b ∧ InR W c
  | .scalar (.load a b) => InR W a ∧ InR W b
  | .scalar (.store a b) => InR W a ∧ InR W b
  | .scalar (.bltz a _) => InR W a
  | .scalar .accept => True
  | .scalar .reject => True
  | .flow r s => InR W r ∧ InR W s

theorem isum_mono {a b : ℕ} (h : a ≤ b) : isum a ≤ isum b :=
  Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem vm_scalar (hW : 1 ≤ W) (i : Instr) (hg : InsGood W (.scalar i)) {pc pc' : ℕ}
    {m m' : ℤ → BitVec W} (hs : scalarNext i pc m = some (pc', m')) {A : St W} {N0 N1 : ℕ}
    (h : VRel A m pc N0 N1) (hw : Win W (4 * N0 + 8)) :
    ∃ N0' t A', N0 ≤ N0' ∧ N0' ≤ N0 + 1 ∧ HExec O (block (.scalar i)) A t [] A' ∧
      VRel A' m' pc' N0' N1 ∧ VFrame A A' ∧
      t + cIns * isum N0 ≤ insC (.scalar i) + 3 * (cGet * (Nat.size N0 + 1) ^ 2) + 100 +
        cIns * isum N0' := by
  cases i with
  | one a =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ := vm_one (O := O) a hW hg h hw
    have := isum_mono h1
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | add a b c =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ :=
      vm_binop (O := O) a b c (.add vX vX vB) (· + ·) (fun A => HExec.add _ _ _ A) hW hg.1 hg.2.1
        hg.2.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | sub a b c =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ :=
      vm_binop (O := O) a b c (.sub vX vX vB) (· - ·) (fun A => HExec.sub _ _ _ A) hW hg.1 hg.2.1
        hg.2.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | mul a b c =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ :=
      vm_binop (O := O) a b c (.mul vX vX vB) (· * ·) (fun A => HExec.mul _ _ _ A) hW hg.1 hg.2.1
        hg.2.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | load a b =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ := vm_load (O := O) a b hW hg.1 hg.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | store a b =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨N0', h1, h2, t, A', E, ⟨hr, hf⟩, ht⟩ := vm_store (O := O) a b hW hg.1 hg.2 h hw
    refine ⟨N0', t, A', h1, h2, E, hr, hf, ?_⟩
    simp only [insC]; rw [Nat.mul_sub] at ht
    have := Nat.mul_le_mul_left cIns (isum_mono h1); omega
  | bltz a target =>
    simp only [scalarNext, Option.some.injEq, Prod.mk.injEq] at hs; obtain ⟨rfl, rfl⟩ := hs
    obtain ⟨t, A', E, ⟨hr, hf⟩, ht⟩ := vm_bltz (O := O) a target hW hg h hw
    refine ⟨N0, t, A', le_rfl, by omega, E, hr, hf, ?_⟩
    simp only [insC]; omega
  | accept => simp [scalarNext] at hs
  | reject => simp [scalarNext] at hs

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_two_pow (hW : 1 ≤ W) : (2 : ℤ) ^ W = 2 * 2 ^ (W - 1) := by
  rw [← pow_succ']; congr 1; omega

theorem vf_toInt_ofInt {z : ℤ} (h1 : -2 ^ (W - 1) ≤ z) (h2 : z < 2 ^ (W - 1)) (hW : 1 ≤ W) :
    (BitVec.ofInt W z).toInt = z := by
  rw [BitVec.toInt_ofInt]
  have := vf_two_pow hW
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem vf_ofInt_inj {a x : ℤ} (h : BitVec.ofInt W a = BitVec.ofInt W x) (hd : |a - x| < 2 ^ W) :
    a = x := by
  have h2 := congrArg BitVec.toNat h
  rw [BitVec.toNat_ofInt, BitVec.toNat_ofInt] at h2
  have hp : (0 : ℤ) < ((2 ^ W : ℕ) : ℤ) := by positivity
  have e1 := Int.emod_nonneg a hp.ne'
  have e2 := Int.emod_nonneg x hp.ne'
  have heq : a % ((2 ^ W : ℕ) : ℤ) = x % ((2 ^ W : ℕ) : ℤ) := by omega
  have hdvd : ((2 ^ W : ℕ) : ℤ) ∣ x - a := Int.ModEq.dvd (n := ((2 ^ W : ℕ) : ℤ)) heq
  have := Int.eq_zero_of_abs_lt_dvd hdvd (by rw [abs_sub_comm]; push_cast; exact hd)
  omega

def vfR0 (W : ℕ) (a : ℤ) : Prop := -2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1)
def vfR1 (W : ℕ) (a : ℤ) : Prop := 2 ^ (W - 1) ≤ a ∧ a < 2 ^ (W - 1) + 2 ^ (W - 2)

theorem vf_vmem_upd0 (hW : 2 ≤ W) {a : ℤ} (ha : vfR0 W a) (v : BitVec W)
    (M0 M1 : BitVec W → BitVec W) :
    VMem W (Function.update M0 (BitVec.ofInt W a) v) M1 = Function.update (VMem W M0 M1) a v := by
  funext x
  unfold vfR0 at ha
  have h2 := vf_two_pow (W := W) (by omega)
  rw [Function.update_apply]
  by_cases hxa : x = a
  · subst hxa; unfold VMem; rw [if_pos ha, if_pos rfl]; simp
  · rw [if_neg hxa]; unfold VMem
    by_cases hx : -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1)
    · rw [if_pos hx, if_pos hx, Function.update_apply, if_neg]
      intro he; exact hxa (vf_ofInt_inj he (by rw [abs_lt]; constructor <;> omega))
    · rw [if_neg hx, if_neg hx]

theorem vf_vmem_upd1 (hW : 2 ≤ W) {a : ℤ} (ha : vfR1 W a) (v : BitVec W)
    (M0 M1 : BitVec W → BitVec W) :
    VMem W M0 (Function.update M1 (BitVec.ofInt W a) v) = Function.update (VMem W M0 M1) a v := by
  funext x
  unfold vfR1 at ha
  have h2 := vf_two_pow (W := W) (by omega)
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < 2 ^ (W - 2) := by positivity
  rw [Function.update_apply]
  by_cases hxa : x = a
  · subst hxa; unfold VMem; rw [if_neg (by omega), if_pos ha, if_pos rfl]; simp
  · rw [if_neg hxa]; unfold VMem
    by_cases hx : -2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1)
    · rw [if_pos hx, if_pos hx]
    · rw [if_neg hx, if_neg hx]
      by_cases hx1 : 2 ^ (W - 1) ≤ x ∧ x < 2 ^ (W - 1) + 2 ^ (W - 2)
      · rw [if_pos hx1, if_pos hx1, Function.update_apply, if_neg]
        intro he; exact hxa (vf_ofInt_inj he (by rw [abs_lt]; constructor <;> omega))
      · rw [if_neg hx1, if_neg hx1]

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_toInt_add {x y : BitVec W} (hW : 1 ≤ W) (h1 : -2 ^ (W - 1) ≤ x.toInt + y.toInt)
    (h2 : x.toInt + y.toInt < 2 ^ (W - 1)) : (x + y).toInt = x.toInt + y.toInt := by
  rw [BitVec.toInt_add]; have := vf_two_pow hW
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem vf_toInt_sub {x y : BitVec W} (hW : 1 ≤ W) (h1 : -2 ^ (W - 1) ≤ x.toInt - y.toInt)
    (h2 : x.toInt - y.toInt < 2 ^ (W - 1)) : (x - y).toInt = x.toInt - y.toInt := by
  rw [BitVec.toInt_sub]; have := vf_two_pow hW
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem vf_toInt_ofInt_hi {z : ℤ} (h1 : 2 ^ (W - 1) ≤ z) (h2 : z < 2 ^ W) (hW : 1 ≤ W) :
    (BitVec.ofInt W z).toInt = z - 2 ^ W := by
  rw [BitVec.toInt_ofInt]
  have := vf_two_pow hW
  have e := Int.sub_bmod_right z (2 ^ W)
  rw [← e]
  apply Int.bmod_eq_of_le_mul_two <;> push_cast <;> omega

theorem vf_toInt_one (hW : 2 ≤ W) : (1 : BitVec W).toInt = 1 := BitVec.toInt_one (by omega)

theorem vf_toNat_eq {x : BitVec W} (h : 0 ≤ x.toInt) : (x.toNat : ℤ) = x.toInt := by
  rw [BitVec.toInt_eq_toNat_cond] at h ⊢
  have h3 : (x.toNat : ℤ) < ((2 ^ W : ℕ) : ℤ) := by exact_mod_cast x.isLt
  split_ifs at h ⊢ with h1
  · rfl
  · omega

def vfRC (O : IntegerQuery → IntegerAnswer) (s : HS) (A : St W) (tr : List IntegerQuery)
    (P : ℕ → St W → Prop) : Prop :=
  ∃ t A', HExec O s A t tr A' ∧ P t A'

theorem vfRC.seq {s1 s2 : HS} {A : St W} {tr1 tr2 : List IntegerQuery} {P1 P : ℕ → St W → Prop}
    (h1 : vfRC O s1 A tr1 P1)
    (h2 : ∀ t1 A1, P1 t1 A1 → vfRC O s2 A1 tr2 (fun t2 A2 => P (t1 + t2) A2)) :
    vfRC O (.seq s1 s2) A (tr1 ++ tr2) P := by
  obtain ⟨t1, A1, E1, p1⟩ := h1
  obtain ⟨t2, A2, E2, p2⟩ := h2 t1 A1 p1
  exact ⟨t1 + t2, A2, HExec.seq _ _ _ _ _ _ _ _ _ E1 E2, p2⟩

theorem vfRC.seq0 {s1 s2 : HS} {A : St W} {P1 P : ℕ → St W → Prop}
    (h1 : vfRC O s1 A [] P1)
    (h2 : ∀ t1 A1, P1 t1 A1 → vfRC O s2 A1 [] (fun t2 A2 => P (t1 + t2) A2)) :
    vfRC O (.seq s1 s2) A [] P := by
  have := vfRC.seq h1 h2; rwa [List.nil_append] at this

theorem vfRC.mono {s : HS} {A : St W} {tr : List IntegerQuery} {P P' : ℕ → St W → Prop}
    (h : vfRC O s A tr P) (hP : ∀ t A', P t A' → P' t A') : vfRC O s A tr P' := by
  obtain ⟨t, A', E, p⟩ := h; exact ⟨t, A', E, hP _ _ p⟩

theorem vfRC.of_runs {s : HS} {A : St W} {c : ℕ} {P : St W → Prop} (h : Runs O s A c P) :
    vfRC O s A [] (fun t A' => P A' ∧ t ≤ c) := by
  obtain ⟨t, A', E, p, ht⟩ := h; exact ⟨t, A', E, p, ht⟩

theorem vfRC.prim {s : HS} {A A' : St W} {t : ℕ} {tr : List IntegerQuery} {P : ℕ → St W → Prop}
    (h : HExec O s A t tr A') (hp : P t A') : vfRC O s A tr P := ⟨t, A', h, hp⟩

theorem vfRC.iteT {c : Fin NV} {a b : HS} {A : St W} {tr : List IntegerQuery}
    {P : ℕ → St W → Prop} (hc : (A.v c).toInt < 0) (h : vfRC O a A tr (fun t A' => P (t + 1) A')) :
    vfRC O (.ite c a b) A tr P := by
  obtain ⟨t, A', E, p⟩ := h; exact ⟨t + 1, A', HExec.iteT _ _ _ _ _ _ _ hc E, p⟩

theorem vfRC.iteF {c : Fin NV} {a b : HS} {A : St W} {tr : List IntegerQuery}
    {P : ℕ → St W → Prop} (hc : ¬ (A.v c).toInt < 0) (h : vfRC O b A tr (fun t A' => P (t + 5) A')) :
    vfRC O (.ite c a b) A tr P := by
  obtain ⟨t, A', E, p⟩ := h; exact ⟨t + 5, A', HExec.iteF _ _ _ _ _ _ _ hc E, p⟩

theorem vfRC.step {s s2 : HS} {A A' : St W} {t : ℕ} {P : ℕ → St W → Prop}
    (h : HExec O s A t [] A') (h2 : vfRC O s2 A' [] (fun t2 A2 => P (t + t2) A2)) :
    vfRC O (.seq s s2) A [] P := by
  obtain ⟨t2, A2, E, p⟩ := h2; exact ⟨t + t2, A2, HExec.seq0 h E, p⟩

theorem vf_setv_setv (A : St W) (x : Fin NV) (a b : BitVec W) :
    (A.setv x a).setv x b = A.setv x b := by
  simp [St.setv]

theorem vfRC.skip {A : St W} {P : ℕ → St W → Prop} (h : P 0 A) : vfRC O .skip A [] P :=
  ⟨0, A, HExec.skip A, h⟩

theorem vf_loop (c : Fin NV) (body : HS) (N : ℕ) (Inv : ℕ → ℕ → St W → Prop)
    (hc : ∀ k t A, k ≤ N → Inv k t A → (A.v c).toInt = (k : ℤ) - N)
    (hstep : ∀ k, k < N → ∀ t A, Inv k t A →
      vfRC O body A [] (fun t' A' => Inv (k + 1) (t + t' + 5) A')) :
    ∀ t A, Inv 0 t A →
      vfRC O (.loop c body) A [] (fun t' A' => ∃ s, Inv N s A' ∧ t + t' = s + 5) := by
  suffices H : ∀ j k, k + j = N → ∀ t A, Inv k t A →
      vfRC O (.loop c body) A [] (fun t' A' => ∃ s, Inv N s A' ∧ t + t' = s + 5) by
    intro t A h; exact H N 0 (by omega) t A h
  intro j
  induction j with
  | zero =>
    intro k hk t A h
    have hkN : k = N := by omega
    subst hkN
    refine ⟨5, A, HExec.loopF _ _ _ ?_, t, h, rfl⟩
    rw [hc k t A le_rfl h]; simp
  | succ j ih =>
    intro k hk t A h
    have hlt : k < N := by omega
    obtain ⟨t1, A1, E1, p1⟩ := hstep k hlt t A h
    obtain ⟨t2, A2, E2, s, p2, hs⟩ := ih (k + 1) (by omega) _ A1 p1
    refine ⟨t1 + 5 + t2, A2, ?_, s, p2, by omega⟩
    have := HExec.loopT (O := O) c body A A1 A2 t1 t2 [] [] (by rw [hc k t A hlt.le h]; omega) E1 E2
    simpa using this

def vfKeep (A1 A : St W) (S : List (Fin NV)) : Prop :=
  (∀ x : Fin NV, 23 ≤ x.val → x.val ≠ 28 → x.val ≠ 29 → x ∉ S → A.v x = A1.v x) ∧
  (∀ t : Fin NA, t.val < 16 → A.a t = A1.a t)

theorem vfKeep.refl (A : St W) (S : List (Fin NV)) : vfKeep A A S :=
  ⟨fun _ _ _ _ _ => rfl, fun _ _ => rfl⟩

theorem vfKeep.trans {A1 A2 A3 : St W} {S : List (Fin NV)} (h1 : vfKeep A1 A2 S)
    (h2 : vfKeep A2 A3 S) : vfKeep A1 A3 S :=
  ⟨fun x a b c d => (h2.1 x a b c d).trans (h1.1 x a b c d),
   fun t a => (h2.2 t a).trans (h1.2 t a)⟩

theorem vfKeep.mono {A1 A : St W} {S S' : List (Fin NV)} (h : vfKeep A1 A S)
    (hS : ∀ x, x ∈ S → x ∈ S') : vfKeep A1 A S' :=
  ⟨fun x a b c d => h.1 x a b c (fun hx => d (hS x hx)), h.2⟩

theorem vfKeep.setv {A1 A : St W} {S : List (Fin NV)} (h : vfKeep A1 A S) (x : Fin NV)
    (w : BitVec W) (hx : x ∈ S ∨ x.val < 23) : vfKeep A1 (A.setv x w) S := by
  refine ⟨fun y a b c d => ?_, h.2⟩
  have : y ≠ x := by rintro rfl; rcases hx with hx | hx; exact d hx; omega
  rw [St.setv_v, if_neg this]; exact h.1 y a b c d

theorem vfKeep.sete {A1 A : St W} {S : List (Fin NV)} (h : vfKeep A1 A S) (n : ℕ)
    (w : BitVec W) : vfKeep A1 (A.sete n w) S := h

theorem vfKeep.dframe {A1 A A' : St W} {S : List (Fin NV)} {I : DI} (h : vfKeep A1 A S)
    (hI : I = J0 ∨ I = J1) (hd : DFrame I A A') : vfKeep A1 A' S := by
  refine ⟨fun x a b c d => ?_, fun t ht => ?_⟩
  · rw [hd.1 x a (by rcases hI with rfl | rfl <;> exact fun he => by subst he; simp_all [J0, J1])]
    exact h.1 x a b c d
  · rw [hd.2.1 t (by
      have h0 : ∀ t : Fin NA, t.val < 16 → t ∉ J0.arrs := by decide
      have h1 : ∀ t : Fin NA, t.val < 16 → t ∉ J1.arrs := by decide
      rcases hI with rfl | rfl; exact h0 t ht; exact h1 t ht)]
    exact h.2 t ht

theorem vf_dinv_congr {I : DI} {A A' : St W} {M : BitVec W → BitVec W} {N : ℕ}
    (h : DInv I A M N) (hv : A'.v I.kv = A.v I.kv) (ha : ∀ t ∈ I.arrs, A'.a t = A.a t) :
    DInv I A' M N := by
  obtain ⟨L, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ := h
  have hoc : A'.a I.oc = A.a I.oc := ha _ (by simp [DI.arrs])
  have hpw : A'.a I.pw = A.a I.pw := ha _ (by simp [DI.arrs])
  have hlk : A'.a I.lk = A.a I.lk := ha _ (by simp [DI.arrs])
  have hlv : A'.a I.lv = A.a I.lv := ha _ (by simp [DI.arrs])
  exact ⟨L, by rw [hv]; exact h1, by rw [hoc]; exact h2, by rw [hpw]; exact h3, h4, h5,
    by rw [hlk, hlv]; exact h6, h7, h8, h9⟩

def vfDS (A : St W) (M0 M1 : BitVec W → BitVec W) (N0 N1 : ℕ) : Prop :=
  DInv J0 A M0 N0 ∧ DInv J1 A M1 N1

theorem vfDS.congr {A A' : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (h28 : A'.v J0.kv = A.v J0.kv) (h29 : A'.v J1.kv = A.v J1.kv)
    (ha : ∀ t : Fin NA, 16 ≤ t.val → A'.a t = A.a t) : vfDS A' M0 M1 N0 N1 := by
  have a0 : ∀ t ∈ J0.arrs, 16 ≤ t.val := by decide
  have a1 : ∀ t ∈ J1.arrs, 16 ≤ t.val := by decide
  exact ⟨vf_dinv_congr h.1 h28 (fun t ht => ha t (a0 t ht)),
    vf_dinv_congr h.2 h29 (fun t ht => ha t (a1 t ht))⟩

theorem vfDS.setv {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (x : Fin NV) (w : BitVec W) (h1 : x.val ≠ 28) (h2 : x.val ≠ 29) :
    vfDS (A.setv x w) M0 M1 N0 N1 := by
  refine h.congr ?_ ?_ (fun _ _ => rfl)
  · rw [St.setv_v, if_neg]; intro he; apply h1; rw [← he]; rfl
  · rw [St.setv_v, if_neg]; intro he; apply h2; rw [← he]; rfl

theorem vfDS.sete {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (n : ℕ) (w : BitVec W) : vfDS (A.sete n w) M0 M1 N0 N1 :=
  h.congr rfl rfl (fun _ _ => rfl)

theorem vf_dget0 {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (hw : Win W (4 * N0 + 4)) :
    Runs O (dget J0) A (cGet * (Nat.size N0 + 1) ^ 2)
      (fun A' => vfDS A' M0 M1 N0 N1 ∧ A'.v dVAL = M0 (A.v dKEY) ∧ DFrame J0 A A') := by
  refine Runs.mono (dget_specX_stub W O J0 J0_good A M0 N0 h.1 hw) le_rfl ?_
  rintro A' ⟨h1, h2, h3, -, -⟩
  have a : ∀ t ∈ J1.arrs, t ∉ J0.arrs := by decide
  exact ⟨⟨h1, vf_dinv_congr h.2 (h3.1 _ (by decide) (by decide))
    (fun t ht => h3.2.1 t (a t ht))⟩, h2, h3⟩

theorem vf_dget1 {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (hw : Win W (4 * N1 + 4)) :
    Runs O (dget J1) A (cGet * (Nat.size N1 + 1) ^ 2)
      (fun A' => vfDS A' M0 M1 N0 N1 ∧ A'.v dVAL = M1 (A.v dKEY) ∧ DFrame J1 A A') := by
  refine Runs.mono (dget_specX_stub W O J1 J1_good A M1 N1 h.2 hw) le_rfl ?_
  rintro A' ⟨h1, h2, h3, -, -⟩
  have a : ∀ t ∈ J0.arrs, t ∉ J1.arrs := by decide
  exact ⟨⟨vf_dinv_congr h.1 (h3.1 _ (by decide) (by decide))
    (fun t ht => h3.2.1 t (a t ht)), h1⟩, h2, h3⟩

theorem vf_dset0 {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (hw : Win W (4 * N0 + 8)) :
    ∃ N', N0 ≤ N' ∧ N' ≤ N0 + 1 ∧
      Runs O (dset J0) A (cGet * (Nat.size N0 + 1) ^ 2 + cIns * (isum N' - isum N0) + 50)
        (fun A' => vfDS A' (Function.update M0 (A.v dKEY) (A.v dIN)) M1 N' N1 ∧
          DFrame J0 A A') := by
  obtain ⟨N', h1, h2, hr⟩ := dset_spec_stub W O J0 J0_good A M0 N0 h.1 hw
  refine ⟨N', h1, h2, Runs.mono hr le_rfl ?_⟩
  rintro A' ⟨d1, d3⟩
  have a : ∀ t ∈ J1.arrs, t ∉ J0.arrs := by decide
  exact ⟨⟨d1, vf_dinv_congr h.2 (d3.1 _ (by decide) (by decide))
    (fun t ht => d3.2.1 t (a t ht))⟩, d3⟩

theorem vf_dset1 {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 : ℕ}
    (h : vfDS A M0 M1 N0 N1) (hw : Win W (4 * N1 + 8)) :
    ∃ N', N1 ≤ N' ∧ N' ≤ N1 + 1 ∧
      Runs O (dset J1) A (cGet * (Nat.size N1 + 1) ^ 2 + cIns * (isum N' - isum N1) + 50)
        (fun A' => vfDS A' M0 (Function.update M1 (A.v dKEY) (A.v dIN)) N0 N' ∧
          DFrame J1 A A') := by
  obtain ⟨N', h1, h2, hr⟩ := dset_spec_stub W O J1 J1_good A M1 N1 h.2 hw
  refine ⟨N', h1, h2, Runs.mono hr le_rfl ?_⟩
  rintro A' ⟨d1, d3⟩
  have a : ∀ t ∈ J0.arrs, t ∉ J1.arrs := by decide
  exact ⟨⟨vf_dinv_congr h.1 (d3.1 _ (by decide) (by decide))
    (fun t ht => d3.2.1 t (a t ht)), d1⟩, d3⟩

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_vaddrS (hW : 3 ≤ W) {base off : Fin NV} (h1 : base ≠ vADR) (h2 : base ≠ vF)
    (A : St W) {b o : ℤ} (hb : (A.v base).toInt = b) (ho : (A.v off).toInt = o)
    (ho0 : 0 ≤ o) (ho1 : o < 2 ^ (W - 2)) :
    vfRC O (vaddrS base off) A [] (fun t A' => t ≤ 20 ∧
      A' = (A.setv vADR (BitVec.ofInt W (b + o))).setv vF
        (if 2 ^ (W - 1) ≤ b + o then BitVec.ofInt W (-1) else BitVec.ofInt W 0)) := by
  have hb1 := BitVec.le_toInt (A.v base)
  have hb2 := BitVec.toInt_lt (x := A.v base)
  rw [hb] at hb1 hb2
  have h2W := vf_two_pow (W := W) (by omega)
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hsum : A.v base + A.v off = BitVec.ofInt W (b + o) := by
    rw [BitVec.ofInt_add, ← hb, ← ho, BitVec.ofInt_toInt, BitVec.ofInt_toInt]
  have hAF : vADR ≠ vF := by decide
  have hc0 := cC_0; have hcm := cC_m1
  unfold vaddrS
  simp only [seqs]
  by_cases hneg : b < 0
  · refine ⟨_, _, HExec.seq0 (HExec.add _ _ _ A) (HExec.seq0 (HExec.setc vF 0 _)
      (HExec.seq0 (HExec.iteT _ _ _ _ _ _ _ ?_ (HExec.skip _)) (HExec.skip _))), ?_, ?_⟩
    · simp [h1, h2, hb, hneg]
    · omega
    · rw [if_neg (by omega), hsum]
  · by_cases hov : 2 ^ (W - 1) ≤ b + o
    · refine ⟨_, _, HExec.seq0 (HExec.add _ _ _ A) (HExec.seq0 (HExec.setc vF 0 _)
        (HExec.seq0 (HExec.iteF _ _ _ _ _ _ _ ?_ (HExec.iteT _ _ _ _ _ _ _ ?_
          (HExec.setc vF (-1) _))) (HExec.skip _))), ?_, ?_⟩
      · simp [h1, h2, hb, hneg]
      · simp only [St.setv_v, if_neg hAF, ↓reduceIte, hsum]
        rw [vf_toInt_ofInt_hi hov (by omega) (by omega)]; omega
      · omega
      · rw [if_pos hov, vf_setv_setv, hsum]
    · refine ⟨_, _, HExec.seq0 (HExec.add _ _ _ A) (HExec.seq0 (HExec.setc vF 0 _)
        (HExec.seq0 (HExec.iteF _ _ _ _ _ _ _ ?_ (HExec.iteF _ _ _ _ _ _ _ ?_
          (HExec.skip _))) (HExec.skip _))), ?_, ?_⟩
      · simp [h1, h2, hb, hneg]
      · simp only [St.setv_v, if_neg hAF, ↓reduceIte, hsum]
        rw [vf_toInt_ofInt (by omega) (by omega) (by omega)]; omega
      · omega
      · rw [if_neg hov, hsum]

theorem vf_vmem_R0 (hW : 2 ≤ W) {a : ℤ} (h1 : -2 ^ (W - 1) ≤ a) (h2 : a < 2 ^ (W - 1))
    (M0 M1 : BitVec W → BitVec W) : VMem W M0 M1 a = M0 (BitVec.ofInt W a) := by
  unfold VMem; rw [if_pos ⟨h1, h2⟩]

theorem vf_vmem_R1 (hW : 2 ≤ W) {a : ℤ} (h1 : 2 ^ (W - 1) ≤ a)
    (h2 : a < 2 ^ (W - 1) + 2 ^ (W - 2))
    (M0 M1 : BitVec W → BitVec W) : VMem W M0 M1 a = M1 (BitVec.ofInt W a) := by
  unfold VMem; rw [if_neg (by omega), if_pos ⟨h1, h2⟩]

theorem vf_vreadX (hW : 3 ≤ W) {base off dst : Fin NV} (h1 : base ≠ vADR) (h2 : base ≠ vF)
    (hd1 : 23 ≤ dst.val) (hd2 : dst.val ≠ 28) (hd3 : dst.val ≠ 29)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ} (hds : vfDS A M0 M1 N0 N1)
    (hw0 : Win W (4 * N0 + 4)) (hw1 : Win W (4 * N1 + 4))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) (hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G)
    {b o : ℤ} (hb : (A.v base).toInt = b) (ho : (A.v off).toInt = o)
    (ho0 : 0 ≤ o) (ho1 : o < 2 ^ (W - 2)) :
    vfRC O (vreadX base off dst) A [] (fun t A' => t ≤ G + 40 ∧ vfDS A' M0 M1 N0 N1 ∧
      A'.v dst = VMem W M0 M1 (b + o) ∧ vfKeep A A' [dst, vADR, vF] ∧ A'.e = A.e) := by
  have hb1 := BitVec.le_toInt (A.v base)
  have hb2 := BitVec.toInt_lt (x := A.v base)
  rw [hb] at hb1 hb2
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < 2 ^ (W - 2) := by positivity
  have hAF : vADR ≠ vF := by decide
  have hKF : dKEY ≠ vF := by decide
  have hKA : dKEY ≠ vADR := by decide
  unfold vreadX
  simp only [seqs]
  refine vfRC.seq0 (vf_vaddrS hW h1 h2 A hb ho ho0 ho1) ?_
  rintro t1 A1 ⟨ht1, hA1⟩
  have hA1v : A1.v vADR = BitVec.ofInt W (b + o) := by rw [hA1]; simp [hAF]
  have hA1f : A1.v vF =
      (if 2 ^ (W - 1) ≤ b + o then BitVec.ofInt W (-1) else BitVec.ofInt W 0) := by
    rw [hA1]; simp
  have hA1e : A1.e = A.e := by rw [hA1]; rfl
  have hds1 : vfDS A1 M0 M1 N0 N1 := by
    rw [hA1]; exact (hds.setv _ _ (by decide) (by decide)).setv _ _ (by decide) (by decide)
  have hk1 : vfKeep A A1 [dst, vADR, vF] := by
    rw [hA1]
    exact ((vfKeep.refl A _).setv _ _ (Or.inl (by simp))).setv _ _ (Or.inl (by simp))
  refine vfRC.step (HExec.mov dKEY vADR A1) ?_
  have hds2 := hds1.setv dKEY (A1.v vADR) (by decide) (by decide)
  have hk2 := hk1.setv dKEY (A1.v vADR) (Or.inr (by decide))
  have hkey : (A1.setv dKEY (A1.v vADR)).v dKEY = BitVec.ofInt W (b + o) := by
    simp [hA1v]
  by_cases hov : 2 ^ (W - 1) ≤ b + o
  · have hc : ((A1.setv dKEY (A1.v vADR)).v vF).toInt < 0 := by
      simp only [St.setv_v, if_neg hKF.symm, hA1f, if_pos hov]
      rw [vf_toInt_ofInt (by omega) (by omega) (by omega)]; omega
    refine vfRC.seq0 (P1 := fun t A' => (vfDS A' M0 M1 N0 N1 ∧
        A'.v dVAL = M1 ((A1.setv dKEY (A1.v vADR)).v dKEY)
        ∧ DFrame J1 (A1.setv dKEY (A1.v vADR)) A') ∧ t ≤ G + 1) (vfRC.iteT hc ?_) ?_
    · exact (vfRC.of_runs (vf_dget1 (O := O) hds2 hw1)).mono (fun t A' h => ⟨h.1, by omega⟩)
    rintro t3 A3 ⟨⟨hds3, hval, hfr⟩, ht3⟩
    refine vfRC.step (HExec.mov dst dVAL A3) (vfRC.skip ?_)
    refine ⟨by omega, hds3.setv dst _ hd2 hd3, ?_, (hk2.dframe (Or.inr rfl) hfr).setv dst _
      (Or.inl (by simp)), ?_⟩
    · simp only [St.setv_v, ↓reduceIte, hval, hkey, hA1v]
      rw [vf_vmem_R1 (by omega) hov (by omega)]
    · simp only [St.setv_e]; rw [hfr.2.2.1]; exact hA1e
  · have hc : ¬ ((A1.setv dKEY (A1.v vADR)).v vF).toInt < 0 := by
      simp only [St.setv_v, if_neg hKF.symm, hA1f, if_neg hov]
      simp
    refine vfRC.seq0 (P1 := fun t A' => (vfDS A' M0 M1 N0 N1 ∧
        A'.v dVAL = M0 ((A1.setv dKEY (A1.v vADR)).v dKEY)
        ∧ DFrame J0 (A1.setv dKEY (A1.v vADR)) A') ∧ t ≤ G + 5) (vfRC.iteF hc ?_) ?_
    · exact (vfRC.of_runs (vf_dget0 (O := O) hds2 hw0)).mono (fun t A' h => ⟨h.1, by omega⟩)
    rintro t3 A3 ⟨⟨hds3, hval, hfr⟩, ht3⟩
    refine vfRC.step (HExec.mov dst dVAL A3) (vfRC.skip ?_)
    refine ⟨by omega, hds3.setv dst _ hd2 hd3, ?_, (hk2.dframe (Or.inl rfl) hfr).setv dst _
      (Or.inl (by simp)), ?_⟩
    · simp only [St.setv_v, ↓reduceIte, hval, hkey, hA1v]
      rw [vf_vmem_R0 (by omega) (by omega) (by omega)]
    · simp only [St.setv_e]; rw [hfr.2.2.1]; exact hA1e

theorem vf_vwriteX (hW : 3 ≤ W) {base off val : Fin NV} (h1 : base ≠ vADR) (h2 : base ≠ vF)
    (hv0 : 23 ≤ val.val) (hv1 : val ≠ vADR) (hv2 : val ≠ vF)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ} (hds : vfDS A M0 M1 N0 N1)
    (hw0 : Win W (4 * N0 + 8)) (hw1 : Win W (4 * N1 + 8))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) (hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G)
    {b o : ℤ} (hb : (A.v base).toInt = b) (ho : (A.v off).toInt = o)
    (ho0 : 0 ≤ o) (ho1 : o < 2 ^ (W - 2)) :
    vfRC O (vwriteX base off val) A [] (fun t A' => ∃ N0' N1' : ℕ, ∃ M0' M1' : BitVec W → BitVec W,
      N0 ≤ N0' ∧ N1 ≤ N1' ∧ N0' + N1' ≤ N0 + N1 + 1 ∧ vfDS A' M0' M1' N0' N1' ∧
      VMem W M0' M1' = Function.update (VMem W M0 M1) (b + o) (A.v val) ∧
      vfKeep A A' [vADR, vF] ∧ A'.e = A.e ∧
      t ≤ G + 100 + cIns * ((isum N0' - isum N0) + (isum N1' - isum N1))) := by
  have hb1 := BitVec.le_toInt (A.v base)
  have hb2 := BitVec.toInt_lt (x := A.v base)
  rw [hb] at hb1 hb2
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hpos : (0 : ℤ) < 2 ^ (W - 2) := by positivity
  have hAF : vADR ≠ vF := by decide
  have hKF : dKEY ≠ vF := by decide
  have hIF : dIN ≠ vF := by decide
  have hIK : dIN ≠ dKEY := by decide
  have hvK : val ≠ dKEY := by intro h; subst h; revert hv0; decide
  unfold vwriteX
  simp only [seqs]
  refine vfRC.seq0 (vf_vaddrS hW h1 h2 A hb ho ho0 ho1) ?_
  rintro t1 A1 ⟨ht1, hA1⟩
  have hA1v : A1.v vADR = BitVec.ofInt W (b + o) := by rw [hA1]; simp [hAF]
  have hA1f : A1.v vF =
      (if 2 ^ (W - 1) ≤ b + o then BitVec.ofInt W (-1) else BitVec.ofInt W 0) := by
    rw [hA1]; simp
  have hA1val : A1.v val = A.v val := by rw [hA1]; simp [hv1, hv2]
  have hA1e : A1.e = A.e := by rw [hA1]; rfl
  have hds1 : vfDS A1 M0 M1 N0 N1 := by
    rw [hA1]; exact (hds.setv _ _ (by decide) (by decide)).setv _ _ (by decide) (by decide)
  have hk1 : vfKeep A A1 [vADR, vF] := by
    rw [hA1]
    exact ((vfKeep.refl A _).setv _ _ (Or.inl (by simp))).setv _ _ (Or.inl (by simp))
  refine vfRC.step (HExec.mov dKEY vADR A1) ?_
  refine vfRC.step (HExec.mov dIN val _) ?_
  set A2 := (A1.setv dKEY (A1.v vADR)).setv dIN ((A1.setv dKEY (A1.v vADR)).v val) with hA2
  have hds2 : vfDS A2 M0 M1 N0 N1 :=
    (hds1.setv dKEY _ (by decide) (by decide)).setv dIN _ (by decide) (by decide)
  have hk2 : vfKeep A A2 [vADR, vF] :=
    (hk1.setv dKEY _ (Or.inr (by decide))).setv dIN _ (Or.inr (by decide))
  have hkey : A2.v dKEY = BitVec.ofInt W (b + o) := by simp [A2, hIK.symm, hA1v]
  have hin : A2.v dIN = A.v val := by simp [A2, hvK, hA1val]
  have hA2f : A2.v vF = A1.v vF := by simp [A2, hKF.symm, hIF.symm]
  have hA2e : A2.e = A.e := hA1e
  by_cases hov : 2 ^ (W - 1) ≤ b + o
  · have hc : (A2.v vF).toInt < 0 := by
      rw [hA2f, hA1f, if_pos hov, vf_toInt_ofInt (by omega) (by omega) (by omega)]; omega
    obtain ⟨N', hN1, hN2, hr⟩ := vf_dset1 (O := O) hds2 hw1
    refine vfRC.seq0 (P1 := fun t A' => (vfDS A' M0 (Function.update M1 (A2.v dKEY) (A2.v dIN))
        N0 N' ∧ DFrame J1 A2 A') ∧
        t ≤ cGet * (Nat.size N1 + 1) ^ 2 + cIns * (isum N' - isum N1) + 50 + 1)
      (vfRC.iteT hc ?_) ?_
    · exact (vfRC.of_runs hr).mono (fun t A' h => ⟨h.1, by omega⟩)
    rintro t3 A3 ⟨⟨hds3, hfr⟩, ht3⟩
    refine vfRC.skip ⟨N0, N', M0, Function.update M1 (A2.v dKEY) (A2.v dIN), le_rfl, hN1,
      by omega, hds3, ?_, hk2.dframe (Or.inr rfl) hfr, by rw [hfr.2.2.1, hA2e], ?_⟩
    · rw [hkey, hin]; exact vf_vmem_upd1 (by omega) ⟨hov, by omega⟩ _ _ _
    · simp only [Nat.sub_self, zero_add]; omega
  · have hc : ¬ (A2.v vF).toInt < 0 := by
      rw [hA2f, hA1f, if_neg hov]; simp
    obtain ⟨N', hN1, hN2, hr⟩ := vf_dset0 (O := O) hds2 hw0
    refine vfRC.seq0 (P1 := fun t A' => (vfDS A' (Function.update M0 (A2.v dKEY) (A2.v dIN)) M1
        N' N1 ∧ DFrame J0 A2 A') ∧
        t ≤ cGet * (Nat.size N0 + 1) ^ 2 + cIns * (isum N' - isum N0) + 50 + 5)
      (vfRC.iteF hc ?_) ?_
    · exact (vfRC.of_runs hr).mono (fun t A' h => ⟨h.1, by omega⟩)
    rintro t3 A3 ⟨⟨hds3, hfr⟩, ht3⟩
    refine vfRC.skip ⟨N', N1, Function.update M0 (A2.v dKEY) (A2.v dIN), M1, hN1, le_rfl,
      by omega, hds3, ?_, hk2.dframe (Or.inl rfl) hfr, by rw [hfr.2.2.1, hA2e], ?_⟩
    · rw [hkey, hin]; exact vf_vmem_upd0 (by omega) ⟨by omega, by omega⟩ _ _ _
    · simp only [Nat.sub_self, add_zero]; omega

theorem vf_vget {key dst : Fin NV} (hd1 : 23 ≤ dst.val) (hd2 : dst.val ≠ 28) (hd3 : dst.val ≠ 29)
    {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ} (hds : vfDS A M0 M1 N0 N1)
    (hw0 : Win W (4 * N0 + 4)) (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) :
    vfRC O (vget key dst) A [] (fun t A' => t ≤ G + 10 ∧ vfDS A' M0 M1 N0 N1 ∧
      A'.v dst = M0 (A.v key) ∧ vfKeep A A' [dst] ∧ A'.e = A.e) := by
  unfold vget
  simp only [seqs]
  refine vfRC.step (HExec.mov dKEY key A) ?_
  have hds1 := hds.setv dKEY (A.v key) (by decide) (by decide)
  refine vfRC.seq0 ((vfRC.of_runs (vf_dget0 (O := O) hds1 hw0))) ?_
  rintro t3 A3 ⟨⟨hds3, hval, hfr⟩, ht3⟩
  refine vfRC.step (HExec.mov dst dVAL A3) (vfRC.skip ?_)
  refine ⟨by omega, hds3.setv dst _ hd2 hd3, ?_,
    (((vfKeep.refl A _).setv dKEY _ (Or.inr (by decide))).dframe (Or.inl rfl) hfr).setv dst _
      (Or.inl (by simp)), ?_⟩
  · simp [hval]
  · simp only [St.setv_e]; rw [hfr.2.2.1]; rfl

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vfRC.seqs_append (l1 l2 : List HS) :
    ∀ {A : St W} {tr1 tr2 : List IntegerQuery} {P1 P : ℕ → St W → Prop},
    vfRC O (seqs l1) A tr1 P1 →
    (∀ t1 A1, P1 t1 A1 → vfRC O (seqs l2) A1 tr2 (fun t2 A2 => P (t1 + t2) A2)) →
    vfRC O (seqs (l1 ++ l2)) A (tr1 ++ tr2) P := by
  induction l1 with
  | nil =>
    intro A tr1 tr2 P1 P h1 h2
    obtain ⟨t, A', E, p⟩ := h1
    change HExec O .skip A t tr1 A' at E
    cases E
    simpa using h2 0 A p
  | cons s r ih =>
    intro A tr1 tr2 P1 P h1 h2
    obtain ⟨t, A', E, p⟩ := h1
    change HExec O (.seq s (seqs r)) A t tr1 A' at E
    cases E with
    | seq _ _ _ A1 _ ta tb tra trb Ea Eb =>
      have h3 := ih (A := A1) (tr1 := trb) (tr2 := tr2) (P1 := fun t A => P1 (ta + t) A)
        (P := fun t A => P (ta + t) A) ⟨tb, A', Eb, p⟩
        (fun t1 A1' hp => (h2 _ _ hp).mono (fun t2 A2 hh => by rwa [Nat.add_assoc] at hh))
      obtain ⟨t', A'', E', p'⟩ := h3
      refine ⟨ta + t', A'', ?_, p'⟩
      rw [List.append_assoc]
      exact HExec.seq _ _ _ _ _ _ _ _ _ Ea E'

theorem vfRC.seqL {s1 s2 : HS} {A : St W} {tr : List IntegerQuery} {P1 P : ℕ → St W → Prop}
    (h1 : vfRC O s1 A [] P1)
    (h2 : ∀ t1 A1, P1 t1 A1 → vfRC O s2 A1 tr (fun t2 A2 => P (t1 + t2) A2)) :
    vfRC O (.seq s1 s2) A tr P := by
  have := vfRC.seq h1 h2; rwa [List.nil_append] at this

theorem vfRC.seqR {s1 s2 : HS} {A : St W} {tr : List IntegerQuery} {P1 P : ℕ → St W → Prop}
    (h1 : vfRC O s1 A tr P1)
    (h2 : ∀ t1 A1, P1 t1 A1 → vfRC O s2 A1 [] (fun t2 A2 => P (t1 + t2) A2)) :
    vfRC O (.seq s1 s2) A tr P := by
  have := vfRC.seq h1 h2; rwa [List.append_nil] at this

theorem vfKeep.sub {A1 A : St W} {S S' : List (Fin NV)} (h : vfKeep A1 A S)
    (hS : ∀ x ∈ S, x ∈ S') : vfKeep A1 A S' := h.mono hS

theorem vfKeep.get {A1 A : St W} {S : List (Fin NV)} (h : vfKeep A1 A S) (x : Fin NV)
    (hx : 23 ≤ x.val ∧ x.val ≠ 28 ∧ x.val ≠ 29 ∧ x ∉ S) : A.v x = A1.v x :=
  h.1 x hx.1 hx.2.1 hx.2.2.1 hx.2.2.2

theorem vf_G_mono {N N' : ℕ} (h : N ≤ N') :
    cGet * (Nat.size N + 1) ^ 2 ≤ cGet * (Nat.size N' + 1) ^ 2 := by
  have := Nat.size_le_size h
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)

theorem vf_qword (hW : 3 ≤ W) {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ}
    (hds : vfDS A M0 M1 N0 N1) (hw0 : Win W (4 * N0 + 4)) (hw1 : Win W (4 * N1 + 4))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) (hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G)
    {b : ℤ} {qb k : ℕ} {e0 : ℕ → BitVec W}
    (hb : (A.v vBASE).toInt = b) (hep : (A.v vEP).toInt = (qb : ℤ) + k)
    (hoff : (A.v vOFF).toInt = k) (hone : A.v vONE = 1)
    (hk : (k : ℤ) + 1 < 2 ^ (W - 2)) (hqk : (qb : ℤ) + k + 1 < 2 ^ (W - 1))
    (he : ∀ j, A.e j = if qb ≤ j ∧ j < qb + k then VMem W M0 M1 (b + ((j - qb : ℕ) : ℤ))
      else e0 j) :
    vfRC O qword A [] (fun t A' => t ≤ G + 50 ∧ vfDS A' M0 M1 N0 N1 ∧
      (A'.v vEP).toInt = (qb : ℤ) + (k + 1 : ℕ) ∧ (A'.v vOFF).toInt = ((k + 1 : ℕ) : ℤ) ∧
      (∀ j, A'.e j = if qb ≤ j ∧ j < qb + (k + 1) then
        VMem W M0 M1 (b + ((j - qb : ℕ) : ℤ)) else e0 j) ∧
      vfKeep A A' [vX, vADR, vF, vEP, vOFF]) := by
  have h1W : (1 : ℤ) ≤ 2 ^ (W - 2) := one_le_pow₀ (by norm_num)
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  unfold qword
  simp only [seqs]
  refine vfRC.seq0 (vf_vreadX (base := vBASE) (off := vOFF) (dst := vX) hW (by decide)
    (by decide) (by decide) (by decide) (by decide) hds hw0 hw1 hG0 hG1 hb hoff
    (by omega) (by omega)) ?_
  rintro t1 A2 ⟨ht1, hds2, hx, hk2, he2⟩
  have hEP2 : A2.v vEP = A.v vEP := hk2.get vEP (by decide)
  have hOFF2 : A2.v vOFF = A.v vOFF := hk2.get vOFF (by decide)
  have hONE2 : A2.v vONE = A.v vONE := hk2.get vONE (by decide)
  have hnat : A2.nat vEP = qb + k := by unfold St.nat; rw [hEP2, hep]; omega
  refine vfRC.step (HExec.eset vEP vX A2 (by rw [hEP2, hep]; omega)) ?_
  refine vfRC.step (HExec.add vEP vEP vONE _) ?_
  refine vfRC.step (HExec.add vOFF vOFF vONE _) (vfRC.skip ?_)
  have hEO : vOFF ≠ vEP := by decide
  have hOE : vONE ≠ vEP := by decide
  have hone1 : (1 : BitVec W).toInt = 1 := vf_toInt_one (by omega)
  refine ⟨by omega, ((hds2.sete _ _).setv vEP _ (by decide) (by decide)).setv vOFF _ (by decide)
    (by decide), ?_, ?_, ?_, ?_⟩
  · simp only [St.setv_v, St.sete_v, if_neg hEO.symm, ↓reduceIte, hEP2, hONE2, hone]
    rw [vf_toInt_add (by omega) (by rw [hone1, hep]; omega) (by rw [hone1, hep]; omega), hone1,
      hep]
    push_cast; ring
  · simp only [St.setv_v, St.sete_v, if_neg hEO, if_neg hOE, ↓reduceIte, hOFF2, hONE2, hone]
    rw [vf_toInt_add (by omega) (by rw [hone1, hoff]; omega) (by rw [hone1, hoff]; omega), hone1,
      hoff]
    push_cast; ring
  · intro j
    simp only [St.setv_e, St.sete_e, hnat, he2, he j, hx]
    by_cases hj : j = qb + k
    · subst hj
      rw [if_pos rfl, if_pos (by omega)]
      congr 2; push_cast; omega
    · rw [if_neg hj]
      by_cases hj2 : qb ≤ j ∧ j < qb + k
      · rw [if_pos hj2, if_pos (by omega)]
      · rw [if_neg hj2, if_neg (by omega)]
  · exact (((hk2.sub (by decide)).sete _ _).setv vEP _ (Or.inl (by decide))).setv vOFF _
      (Or.inl (by decide))

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_phase1 (req resp : ℤ) {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ}
    (hds : vfDS A M0 M1 N0 N1) (hw0 : Win W (4 * N0 + 4))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) :
    vfRC O (seqs [.setc vA req, vget vA vBASE, .setc vA resp, vget vA vRB, .mov vEP vQB,
      .setc vOFF 0]) A []
      (fun t A' => t ≤ cC req + cC resp + 2 * G + 30 ∧ vfDS A' M0 M1 N0 N1 ∧
        A'.v vBASE = M0 (BitVec.ofInt W req) ∧ A'.v vRB = M0 (BitVec.ofInt W resp) ∧
        A'.v vEP = A.v vQB ∧ A'.v vOFF = BitVec.ofInt W 0 ∧
        vfKeep A A' [vA, vBASE, vRB, vEP, vOFF] ∧ A'.e = A.e) := by
  simp only [seqs]
  refine vfRC.step (HExec.setc vA req A) ?_
  refine vfRC.seq0 (vf_vget (key := vA) (dst := vBASE) (by decide) (by decide) (by decide)
    (hds.setv vA _ (by decide) (by decide)) hw0 hG0) ?_
  rintro t1 A1 ⟨ht1, hds1, hv1, hk1, he1⟩
  refine vfRC.step (HExec.setc vA resp A1) ?_
  refine vfRC.seq0 (vf_vget (key := vA) (dst := vRB) (by decide) (by decide) (by decide)
    (hds1.setv vA _ (by decide) (by decide)) hw0 hG0) ?_
  rintro t2 A2 ⟨ht2, hds2, hv2, hk2, he2⟩
  refine vfRC.step (HExec.mov vEP vQB A2) ?_
  refine vfRC.step (HExec.setc vOFF 0 _) (vfRC.skip ?_)
  have hc0 := cC_0
  have k1 : vfKeep A (A.setv vA (BitVec.ofInt W req)) [vA, vBASE, vRB, vEP, vOFF] :=
    (vfKeep.refl A _).setv _ _ (Or.inl (by decide))
  have k2 : vfKeep A A1 [vA, vBASE, vRB, vEP, vOFF] := k1.trans (hk1.sub (by decide))
  have k3 : vfKeep A (A1.setv vA (BitVec.ofInt W resp)) [vA, vBASE, vRB, vEP, vOFF] :=
    k2.setv _ _ (Or.inl (by decide))
  have k4 : vfKeep A A2 [vA, vBASE, vRB, vEP, vOFF] := k3.trans (hk2.sub (by decide))
  have hQB2 : A2.v vQB = A.v vQB := k4.get vQB (by decide)
  have hB2 : A2.v vBASE = A1.v vBASE := by
    rw [hk2.get vBASE (by decide)]; simp (config := { decide := true })
  refine ⟨by omega, (hds2.setv vEP _ (by decide) (by decide)).setv vOFF _ (by decide)
    (by decide), ?_, ?_, ?_, ?_, (k4.setv _ _ (Or.inl (by decide))).setv _ _ (Or.inl (by decide)),
    ?_⟩
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    rw [hB2, hv1]; simp
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    rw [hv2]; simp
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    exact hQB2
  · simp
  · simp only [St.setv_e]; rw [he2]; simp only [St.setv_e]; rw [he1]; rfl

def vfQI (A0 : St W) (S : List (Fin NV)) (A : St W) (M0 M1 : BitVec W → BitVec W) (N0 N1 : ℕ)
    (b : ℤ) (qb k : ℕ) (e0 : ℕ → BitVec W) : Prop :=
  vfDS A M0 M1 N0 N1 ∧ (A.v vEP).toInt = (qb : ℤ) + k ∧ (A.v vOFF).toInt = k ∧
  (∀ j, A.e j = if qb ≤ j ∧ j < qb + k then VMem W M0 M1 (b + ((j - qb : ℕ) : ℤ)) else e0 j) ∧
  vfKeep A0 A S

theorem vf_qword' (hW : 3 ≤ W) {A0 A : St W} {S : List (Fin NV)} {M0 M1 : BitVec W → BitVec W}
    {N0 N1 G : ℕ} {b : ℤ} {qb k : ℕ} {e0 : ℕ → BitVec W}
    (hS : ∀ x ∈ [vX, vADR, vF, vEP, vOFF], x ∈ S) (hSb : vBASE ∉ S) (hSo : vONE ∉ S)
    (hb0 : (A0.v vBASE).toInt = b) (hone0 : A0.v vONE = 1)
    (hw0 : Win W (4 * N0 + 4)) (hw1 : Win W (4 * N1 + 4))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) (hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G)
    (hk : (k : ℤ) + 1 < 2 ^ (W - 2)) (hqk : (qb : ℤ) + k + 1 < 2 ^ (W - 1))
    (h : vfQI A0 S A M0 M1 N0 N1 b qb k e0) :
    vfRC O qword A [] (fun t A' => t ≤ G + 50 ∧ vfQI A0 S A' M0 M1 N0 N1 b qb (k + 1) e0 ∧
      vfKeep A A' [vX, vADR, vF, vEP, vOFF]) := by
  obtain ⟨hds, hep, hoff, he, hkp⟩ := h
  refine (vf_qword hW hds hw0 hw1 hG0 hG1
    (by rw [hkp.get vBASE ⟨by decide, by decide, by decide, hSb⟩]; exact hb0) hep hoff
    (by rw [hkp.get vONE ⟨by decide, by decide, by decide, hSo⟩]; exact hone0) hk hqk he).mono ?_
  rintro t A' ⟨ht, hds', hep', hoff', he', hk'⟩
  exact ⟨ht, ⟨hds', hep', hoff', he', hkp.trans (hk'.sub hS)⟩, hk'⟩

theorem vf_toInt_small {x : BitVec W} {c : ℕ} (hW : 3 ≤ W) (h : x.toNat = c)
    (hc : (c : ℤ) < 2 ^ (W - 3)) : x.toInt = c := by
  have h3 : (2 : ℤ) ^ W = 8 * 2 ^ (W - 3) := by
    rw [show (8 : ℤ) = 2 ^ 3 by norm_num, ← pow_add]; congr 1; omega
  rw [BitVec.toInt_eq_toNat_of_lt, h]
  have : ((2 * x.toNat : ℕ) : ℤ) < ((2 ^ W : ℕ) : ℤ) := by push_cast; rw [h]; omega
  exact_mod_cast this

theorem vf_phase2 (hW : 3 ≤ W) {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 G : ℕ}
    (hds : vfDS A M0 M1 N0 N1)
    (hw0 : Win W (4 * N0 + 4)) (hw1 : Win W (4 * N1 + 4))
    (hG0 : cGet * (Nat.size N0 + 1) ^ 2 ≤ G) (hG1 : cGet * (Nat.size N1 + 1) ^ 2 ≤ G)
    {b : ℤ} {qb count n : ℕ}
    (hb : (A.v vBASE).toInt = b) (hqb : (A.v vQB).toInt = qb) (hep : A.v vEP = A.v vQB)
    (hoff : A.v vOFF = BitVec.ofInt W 0) (hone : A.v vONE = 1)
    (hcnt : (VMem W M0 M1 (b + 1)).toNat = count) (hn : (VMem W M0 M1 b).toNat = n)
    (hsz : (qb : ℤ) + 4 * count + n + 8 < 2 ^ (W - 3)) :
    vfRC O (seqs [qword, qword, qword, qword, .add vT vQB vONE, .eget vCNT vT, .eget vNN vQB,
      .setc vC 0, .sub vC vC vCNT,
      .loop vC (seqs [qword, qword, qword, .add vC vC vONE])]) A []
      (fun t A' => t ≤ (4 + 3 * count) * (G + 50) + 6 * count + 60 ∧
        vfQI A [vX, vADR, vF, vEP, vOFF, vT, vCNT, vNN, vC] A' M0 M1 N0 N1 b qb
          (4 + 3 * count) A.e ∧
        (A'.v vCNT).toInt = count ∧ (A'.v vNN).toInt = n) := by
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have h4 : (2 : ℤ) ^ (W - 2) = 2 * 2 ^ (W - 3) := by rw [← pow_succ']; congr 1; omega
  have hone1 : (1 : BitVec W).toInt = 1 := vf_toInt_one (by omega)
  have hc0 := cC_0
  have hQ0 : vfQI A [vX, vADR, vF, vEP, vOFF, vT, vCNT, vNN, vC] A M0 M1 N0 N1 b qb 0 A.e :=
    ⟨hds, by rw [hep, hqb]; simp, by rw [hoff]; simp, fun j => by rw [if_neg (by omega)],
      vfKeep.refl A _⟩
  simp only [seqs]
  refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hb hone hw0 hw1 hG0 hG1
    (by push_cast; omega) (by push_cast; omega) hQ0) ?_
  rintro t1 A1 ⟨ht1, hQ1, -⟩
  refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hb hone hw0 hw1 hG0 hG1
    (by push_cast; omega) (by push_cast; omega) hQ1) ?_
  rintro t2 A2 ⟨ht2, hQ2, -⟩
  refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hb hone hw0 hw1 hG0 hG1
    (by push_cast; omega) (by push_cast; omega) hQ2) ?_
  rintro t3 A3 ⟨ht3, hQ3, -⟩
  refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hb hone hw0 hw1 hG0 hG1
    (by push_cast; omega) (by push_cast; omega) hQ3) ?_
  rintro t4 A4 ⟨ht4, hQ4, -⟩
  obtain ⟨hds4, hep4, hoff4, he4, hk4⟩ := hQ4
  have hQB4 : A4.v vQB = A.v vQB := hk4.get vQB (by decide)
  have hONE4 : A4.v vONE = 1 := by rw [hk4.get vONE (by decide)]; exact hone
  have hBASE4 : A4.v vBASE = A.v vBASE := hk4.get vBASE (by decide)
  refine vfRC.step (HExec.add vT vQB vONE A4) ?_
  have hT5 : ((A4.setv vT (A4.v vQB + A4.v vONE)).v vT).toInt = (qb : ℤ) + 1 := by
    simp only [St.setv_v, ↓reduceIte, hQB4, hONE4]
    rw [vf_toInt_add (by omega) (by rw [hqb, hone1]; omega) (by rw [hqb, hone1]; omega), hqb,
      hone1]
  refine vfRC.step (HExec.eget vCNT vT _ (by rw [hT5]; omega)) ?_
  refine vfRC.step (HExec.eget vNN vQB _ (by
    simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]; rw [hQB4, hqb]; omega)) ?_
  refine vfRC.step (HExec.setc vC 0 _) ?_
  refine vfRC.step (HExec.sub vC vC vCNT _) ?_
  set A5 := A4.setv vT (A4.v vQB + A4.v vONE) with hA5
  set A6 := A5.setv vCNT (A5.e (A5.nat vT)) with hA6
  set A7 := A6.setv vNN (A6.e (A6.nat vQB)) with hA7
  set A8 := A7.setv vC (BitVec.ofInt W 0) with hA8
  set A9 := A8.setv vC (A8.v vC - A8.v vCNT) with hA9
  have hcI : (VMem W M0 M1 (b + 1)).toInt = count := vf_toInt_small hW hcnt (by omega)
  have hnI : (VMem W M0 M1 b).toInt = n := vf_toInt_small hW hn (by omega)
  have hCNT6 : A6.v vCNT = VMem W M0 M1 (b + 1) := by
    have hn5 : A5.nat vT = qb + 1 := by unfold St.nat; rw [hT5]; omega
    simp only [hA6, St.setv_v, ↓reduceIte, hn5]
    rw [hA5, St.setv_e, he4, if_pos (by omega)]
    congr 2; push_cast; omega
  have hNN7 : A7.v vNN = VMem W M0 M1 b := by
    have hn6 : A6.nat vQB = qb := by
      unfold St.nat
      simp (config := { decide := true }) only [hA6, hA5, St.setv_v, ↓reduceIte]
      rw [hQB4, hqb]; omega
    simp only [hA7, St.setv_v, ↓reduceIte, hn6]
    rw [hA6, St.setv_e, hA5, St.setv_e, he4, if_pos (by omega)]
    simp
  have hCNT9 : A9.v vCNT = VMem W M0 M1 (b + 1) := by
    simp (config := { decide := true }) only [hA9, hA8, hA7, St.setv_v, ↓reduceIte]; exact hCNT6
  have hNN9 : A9.v vNN = VMem W M0 M1 b := by
    simp (config := { decide := true }) only [hA9, hA8, St.setv_v, ↓reduceIte]; exact hNN7
  have hC9 : (A9.v vC).toInt = 0 - (count : ℤ) := by
    simp (config := { decide := true }) only [hA9, hA8, St.setv_v, ↓reduceIte]
    rw [show A7.v vCNT = VMem W M0 M1 (b + 1) by
      simp (config := { decide := true }) only [hA7, St.setv_v, ↓reduceIte]; exact hCNT6]
    rw [vf_toInt_sub (by omega) (by simp [hcI]; omega) (by simp [hcI]; omega), hcI]; simp
  have hds9 : vfDS A9 M0 M1 N0 N1 :=
    ((((hds4.setv vT _ (by decide) (by decide)).setv vCNT _ (by decide) (by decide)).setv vNN _
      (by decide) (by decide)).setv vC _ (by decide) (by decide)).setv vC _ (by decide) (by decide)
  have hk9 : vfKeep A A9 [vX, vADR, vF, vEP, vOFF, vT, vCNT, vNN, vC] :=
    ((((hk4.setv vT _ (Or.inl (by decide))).setv vCNT _ (Or.inl (by decide))).setv vNN _
      (Or.inl (by decide))).setv vC _ (Or.inl (by decide))).setv vC _ (Or.inl (by decide))
  have hEP9 : A9.v vEP = A4.v vEP := by
    simp (config := { decide := true }) only [hA9, hA8, hA7, hA6, hA5, St.setv_v, ↓reduceIte]
  have hOFF9 : A9.v vOFF = A4.v vOFF := by
    simp (config := { decide := true }) only [hA9, hA8, hA7, hA6, hA5, St.setv_v, ↓reduceIte]
  have hE9 : A9.e = A4.e := rfl
  have hBASE9 : (A9.v vBASE).toInt = b := by
    rw [hk9.get vBASE (by decide)]; exact hb
  have hONE9 : A9.v vONE = 1 := by rw [hk9.get vONE (by decide)]; exact hone

  refine vfRC.seq0 (vf_loop (O := O) vC (seqs [qword, qword, qword, .add vC vC vONE]) count
    (fun i t B => vfQI A9 [vX, vADR, vF, vEP, vOFF, vC] B M0 M1 N0 N1 b qb (4 + 3 * i) A.e ∧
      (B.v vC).toInt = (i : ℤ) - count ∧ t ≤ i * (3 * (G + 50) + 6))
    (fun k t B _ h => h.2.1) ?_ 0 A9 ⟨⟨hds9, by rw [hEP9, hep4], by rw [hOFF9, hoff4],
      fun j => by rw [hE9, he4 j], vfKeep.refl A9 _⟩, by rw [hC9]; simp, by simp⟩) ?_
  · intro i hi t B ⟨hQ, hC, ht⟩
    simp only [seqs]
    refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hBASE9 hONE9 hw0 hw1 hG0
      hG1 (by push_cast; omega) (by push_cast; omega) hQ) ?_
    rintro s1 B1 ⟨hs1, hQ1, hl1⟩
    refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hBASE9 hONE9 hw0 hw1 hG0
      hG1 (by push_cast; omega) (by push_cast; omega) hQ1) ?_
    rintro s2 B2 ⟨hs2, hQ2, hl2⟩
    refine vfRC.seq0 (vf_qword' hW (by decide) (by decide) (by decide) hBASE9 hONE9 hw0 hw1 hG0
      hG1 (by push_cast; omega) (by push_cast; omega) hQ2) ?_
    rintro s3 B3 ⟨hs3, hQ3, hl3⟩
    refine vfRC.step (HExec.add vC vC vONE B3) (vfRC.skip ?_)
    have hC3 : B3.v vC = B.v vC := by
      rw [hl3.get vC (by decide), hl2.get vC (by decide), hl1.get vC (by decide)]
    have hONE3 : B3.v vONE = 1 := by
      rw [hQ3.2.2.2.2.get vONE (by decide)]; exact hONE9
    obtain ⟨d3, e3, o3, x3, k3⟩ := hQ3
    have harith : 4 + 3 * (i + 1) = 4 + 3 * i + 1 + 1 + 1 := by ring
    refine ⟨⟨d3.setv vC _ (by decide) (by decide), ?_, ?_, ?_, k3.setv vC _ (Or.inl (by decide))⟩,
      ?_, ?_⟩
    · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]; rw [e3, harith]
    · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]; rw [o3, harith]
    · intro j; rw [St.setv_e, x3 j, harith]
    · simp only [St.setv_v, ↓reduceIte]
      rw [hC3, hONE3, vf_toInt_add (by omega) (by rw [hC, hone1]; omega)
        (by rw [hC, hone1]; omega), hC, hone1]; push_cast; ring
    · rw [Nat.add_mul, one_mul]; omega
  · rintro s Bf ⟨r, ⟨⟨df, ef, of, xf, kf⟩, hCf, hr⟩, hsr⟩
    refine vfRC.skip ⟨?_, ⟨df, ef, of, xf, hk9.trans (kf.sub (by decide))⟩, ?_, ?_⟩
    · have : r ≤ count * (3 * (G + 50) + 6) := hr
      have e1 : (4 + 3 * count) * (G + 50) = 4 * (G + 50) + count * (3 * (G + 50)) := by ring
      have e2 : count * (3 * (G + 50) + 6) = count * (3 * (G + 50)) + 6 * count := by ring
      omega
    · rw [kf.get vCNT (by decide), hCNT9, hcI]
    · rw [kf.get vNN (by decide), hNN9, hnI]

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_isum_mono {a b : ℕ} (h : a ≤ b) : isum a ≤ isum b := by
  unfold isum
  exact Finset.sum_le_sum_of_subset (Finset.range_subset_range.mpr h)

theorem vf_win_mono {k k' : ℕ} (h : k ≤ k') (hw : Win W k') : Win W k := by
  unfold Win at *; omega

theorem vf_phase3 {A : St W} {qb ab : ℕ} {Q : IntegerQuery}
    (hqb : (A.v vQB).toInt = qb) (hep : (A.v vEP).toInt = ab) (hQ : readE A.e qb = Q)
    (hv : Q.Valid) :
    vfRC O (seqs [.mov vAB vEP, .flow vQB vAB]) A [Q]
      (fun t A' => t = 2 + (4 + 4 * Q.graph.arcs.length + 2 * Q.graph.n) ∧
        A'.v = (A.setv vAB (A.v vEP)).v ∧ A'.a = A.a ∧
        A'.e = writeE A.e ab Q (O Q)) := by
  simp only [seqs]
  refine vfRC.seqL (vfRC.prim (HExec.mov vAB vEP A) (P := fun t A' => t = 2 ∧
    A' = A.setv vAB (A.v vEP)) ⟨rfl, rfl⟩) ?_
  rintro t1 A1 ⟨rfl, rfl⟩
  have hq : ((A.setv vAB (A.v vEP)).v vQB).toInt = qb := by
    simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]; exact hqb
  have hr : ((A.setv vAB (A.v vEP)).v vAB).toInt = ab := by simp [hep]
  have hnq : (A.setv vAB (A.v vEP)).nat vQB = qb := by unfold St.nat; rw [hq]; simp
  have hnr : (A.setv vAB (A.v vEP)).nat vAB = ab := by unfold St.nat; rw [hr]; simp
  have hQ' : readE (A.setv vAB (A.v vEP)).e ((A.setv vAB (A.v vEP)).nat vQB) = Q := by
    rw [hnq]; exact hQ
  have E := HExec.flow (O := O) vQB vAB (A.setv vAB (A.v vEP)) (by rw [hq]; omega)
    (by rw [hr]; omega) (by rw [hQ']; exact hv)
  rw [hQ', hnr] at E
  refine vfRC.seqR (vfRC.prim E (P := fun t A' => t = 4 + 4 * Q.graph.arcs.length +
    2 * Q.graph.n ∧ A' = ⟨(A.setv vAB (A.v vEP)).v, A.a, writeE A.e ab Q (O Q)⟩) ⟨rfl, rfl⟩) ?_
  rintro t2 A2 ⟨rfl, rfl⟩
  exact vfRC.skip ⟨by omega, rfl, rfl, rfl⟩

def vfWI (Am : St W) (B : St W) (M0 M1 : BitVec W → BitVec W) (N0 N1 : ℕ) (rb : ℤ) (ab Lw : ℕ)
    (e2 : ℕ → BitVec W) (k t G : ℕ) : Prop :=
  ∃ N0' N1' : ℕ, ∃ M0' M1' : BitVec W → BitVec W,
    N0 ≤ N0' ∧ N1 ≤ N1' ∧ N0' + N1' ≤ N0 + N1 + k ∧ vfDS B M0' M1' N0' N1' ∧
    (∀ a, VMem W M0' M1' a = if rb ≤ a ∧ a < rb + k then e2 (ab + (a - rb).toNat)
      else VMem W M0 M1 a) ∧
    (B.v vEP).toInt = (ab : ℤ) + k ∧ (B.v vOFF).toInt = k ∧ (B.v vC).toInt = (k : ℤ) - Lw ∧
    B.e = e2 ∧ vfKeep Am B [vX, vADR, vF, vEP, vOFF, vC] ∧
    t ≤ k * (G + 115) + cIns * ((isum N0' - isum N0) + (isum N1' - isum N1))

theorem vf_copy_step (hW : 3 ≤ W) {Am B : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 Nt G : ℕ}
    {rb : ℤ} {ab Lw : ℕ} {e2 : ℕ → BitVec W} {k t : ℕ}
    (hrb : (Am.v vRB).toInt = rb) (hone : Am.v vONE = 1)
    (hNt : N0 + N1 + Lw ≤ Nt) (hwin : Win W (8 * Nt + 8))
    (hG : cGet * (Nat.size Nt + 1) ^ 2 ≤ G)
    (hk : k < Lw) (hL1 : (Lw : ℤ) + 1 < 2 ^ (W - 2)) (hL2 : (ab : ℤ) + Lw + 1 < 2 ^ (W - 1))
    (h : vfWI Am B M0 M1 N0 N1 rb ab Lw e2 k t G) :
    vfRC O (seqs [.eget vX vEP, vwriteX vRB vOFF vX, .add vEP vEP vONE, .add vOFF vOFF vONE,
      .add vC vC vONE]) B [] (fun t' B' => vfWI Am B' M0 M1 N0 N1 rb ab Lw e2 (k + 1)
        (t + t' + 5) G) := by
  obtain ⟨N0', N1', M0', M1', hn0, hn1, hn01, hds, hmap, hep, hoff, hc, he, hkp, ht⟩ := h
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hone1 : (1 : BitVec W).toInt = 1 := vf_toInt_one (by omega)
  simp only [seqs]
  refine vfRC.step (HExec.eget vX vEP B (by rw [hep]; omega)) ?_
  have hnat : B.nat vEP = ab + k := by unfold St.nat; rw [hep]; omega
  set B1 := B.setv vX (B.e (B.nat vEP)) with hB1
  have hds1 : vfDS B1 M0' M1' N0' N1' := hds.setv _ _ (by decide) (by decide)
  have hRB1 : (B1.v vRB).toInt = rb := by
    rw [hB1, St.setv_v, if_neg (by decide), hkp.get vRB (by decide), hrb]
  have hOFF1 : (B1.v vOFF).toInt = k := by rw [hB1, St.setv_v, if_neg (by decide), hoff]
  have hX1 : B1.v vX = e2 (ab + k) := by rw [hB1, St.setv_v, if_pos rfl, hnat, he]
  have hw0 : Win W (4 * N0' + 8) := vf_win_mono (by omega) hwin
  have hw1 : Win W (4 * N1' + 8) := vf_win_mono (by omega) hwin
  have hG0 : cGet * (Nat.size N0' + 1) ^ 2 ≤ G := (vf_G_mono (by omega)).trans hG
  have hG1 : cGet * (Nat.size N1' + 1) ^ 2 ≤ G := (vf_G_mono (by omega)).trans hG
  refine vfRC.seq0 (vf_vwriteX (base := vRB) (off := vOFF) (val := vX) hW (by decide) (by decide)
    (by decide) (by decide) (by decide) hds1 hw0 hw1 hG0 hG1 hRB1 hOFF1 (by omega)
    (by omega)) ?_
  rintro tw B2 ⟨N0'', N1'', M0'', M1'', h0, h1, h01, hds2, hmap2, hk2, he2, htw⟩
  have hEP2 : B2.v vEP = B.v vEP := by
    rw [hk2.get vEP (by decide), hB1, St.setv_v, if_neg (by decide)]
  have hOFF2 : B2.v vOFF = B.v vOFF := by
    rw [hk2.get vOFF (by decide), hB1, St.setv_v, if_neg (by decide)]
  have hC2 : B2.v vC = B.v vC := by
    rw [hk2.get vC (by decide), hB1, St.setv_v, if_neg (by decide)]
  have hONE2 : B2.v vONE = 1 := by
    rw [hk2.get vONE (by decide), hB1, St.setv_v, if_neg (by decide),
      hkp.get vONE (by decide), hone]
  refine vfRC.step (HExec.add vEP vEP vONE B2) ?_
  refine vfRC.step (HExec.add vOFF vOFF vONE _) ?_
  refine vfRC.step (HExec.add vC vC vONE _) (vfRC.skip ?_)
  have i1 := vf_isum_mono hn0
  have i2 := vf_isum_mono hn1
  have i3 := vf_isum_mono h0
  have i4 := vf_isum_mono h1
  refine ⟨N0'', N1'', M0'', M1'', hn0.trans h0, hn1.trans h1, by omega,
    ((hds2.setv _ _ (by decide) (by decide)).setv _ _ (by decide) (by decide)).setv _ _
      (by decide) (by decide), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    rw [hmap2, Function.update_apply]
    by_cases ha : a = rb + k
    · rw [if_pos ha, if_pos (by omega), hX1]; congr 2; subst ha; simp
    · rw [if_neg ha, hmap a]
      by_cases ha2 : rb ≤ a ∧ a < rb + k
      · rw [if_pos ha2, if_pos (by omega)]
      · rw [if_neg ha2, if_neg (by omega)]
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    rw [hEP2, hONE2, vf_toInt_add (by omega) (by rw [hep, hone1]; omega)
      (by rw [hep, hone1]; omega), hep, hone1]; push_cast; ring
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    rw [hOFF2, hONE2, vf_toInt_add (by omega) (by rw [hoff, hone1]; omega)
      (by rw [hoff, hone1]; omega), hoff, hone1]; push_cast; ring
  · simp (config := { decide := true }) only [St.setv_v, ↓reduceIte]
    rw [hC2, hONE2, vf_toInt_add (by omega) (by rw [hc, hone1]; omega)
      (by rw [hc, hone1]; omega), hc, hone1]; push_cast; ring
  · simp only [St.setv_e]; rw [he2, hB1, St.setv_e, he]
  · exact ((((hkp.setv vX _ (Or.inl (by decide))).trans (hk2.sub (by decide))).setv vEP _
      (Or.inl (by decide))).setv vOFF _ (Or.inl (by decide))).setv vC _ (Or.inl (by decide))
  · simp only [cIns] at ht htw ⊢
    rw [Nat.add_mul, one_mul]
    omega

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ} {O : IntegerQuery → IntegerAnswer}

theorem vf_phase4 (hW : 3 ≤ W) {A : St W} {M0 M1 : BitVec W → BitVec W} {N0 N1 Nt G : ℕ}
    {rb : ℤ} {ab count n : ℕ} {e2 : ℕ → BitVec W}
    (hds : vfDS A M0 M1 N0 N1) (hab : (A.v vAB).toInt = ab) (hcnt : (A.v vCNT).toInt = count)
    (hnn : (A.v vNN).toInt = n) (hrb : (A.v vRB).toInt = rb) (hone : A.v vONE = 1)
    (he : A.e = e2) (hNt : N0 + N1 + (count + n) ≤ Nt) (hwin : Win W (8 * Nt + 8))
    (hG : cGet * (Nat.size Nt + 1) ^ 2 ≤ G)
    (hL1 : ((count + n : ℕ) : ℤ) + 1 < 2 ^ (W - 2))
    (hL2 : (ab : ℤ) + (count + n : ℕ) + 1 < 2 ^ (W - 1)) :
    vfRC O (seqs [.setc vOFF 0, .mov vEP vAB, .setc vC 0, .sub vC vC vCNT, .sub vC vC vNN,
      .loop vC (seqs [.eget vX vEP, vwriteX vRB vOFF vX, .add vEP vEP vONE, .add vOFF vOFF vONE,
        .add vC vC vONE])]) A []
      (fun t A' => ∃ s, vfWI A A' M0 M1 N0 N1 rb ab (count + n) e2 (count + n) s G ∧
        t ≤ s + 20) := by
  have h3 : (2 : ℤ) ^ (W - 1) = 2 * 2 ^ (W - 2) := by rw [← pow_succ']; congr 1; omega
  have hc0 := cC_0
  simp only [seqs]
  refine vfRC.step (HExec.setc vOFF 0 A) ?_
  refine vfRC.step (HExec.mov vEP vAB _) ?_
  refine vfRC.step (HExec.setc vC 0 _) ?_
  refine vfRC.step (HExec.sub vC vC vCNT _) ?_
  refine vfRC.step (HExec.sub vC vC vNN _) ?_
  set A1 := (A.setv vOFF (BitVec.ofInt W 0)).setv vEP ((A.setv vOFF (BitVec.ofInt W 0)).v vAB)
    with hA1
  set A2 := A1.setv vC (BitVec.ofInt W 0) with hA2
  set A3 := A2.setv vC (A2.v vC - A2.v vCNT) with hA3
  set A4 := A3.setv vC (A3.v vC - A3.v vNN) with hA4
  have hcnt2 : A2.v vCNT = A.v vCNT := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte]
  have hnn3 : A3.v vNN = A.v vNN := by
    simp (config := { decide := true }) only [hA3, hA2, hA1, St.setv_v, ↓reduceIte]
  have hC3 : (A3.v vC).toInt = -(count : ℤ) := by
    simp only [hA3, St.setv_v, ↓reduceIte]
    rw [hcnt2, hA2, St.setv_v, if_pos rfl, vf_toInt_sub (by omega) (by simp [hcnt]; omega)
      (by simp [hcnt]; omega), hcnt]; simp
  have hC4 : (A4.v vC).toInt = (0 : ℤ) - (count + n : ℕ) := by
    simp only [hA4, St.setv_v, ↓reduceIte]
    rw [hnn3, vf_toInt_sub (by omega) (by rw [hC3, hnn]; omega) (by rw [hC3, hnn]; omega), hC3,
      hnn]; push_cast; ring
  have hEP4 : (A4.v vEP).toInt = (ab : ℤ) + (0 : ℕ) := by
    simp (config := { decide := true }) only [hA4, hA3, hA2, hA1, St.setv_v, ↓reduceIte]
    rw [hab]; simp
  have hOFF4 : (A4.v vOFF).toInt = ((0 : ℕ) : ℤ) := by
    simp (config := { decide := true }) only [hA4, hA3, hA2, hA1, St.setv_v, ↓reduceIte]
    simp
  have hds4 : vfDS A4 M0 M1 N0 N1 :=
    ((((hds.setv vOFF _ (by decide) (by decide)).setv vEP _ (by decide) (by decide)).setv vC _
      (by decide) (by decide)).setv vC _ (by decide) (by decide)).setv vC _ (by decide) (by decide)
  have hk4 : vfKeep A A4 [vX, vADR, vF, vEP, vOFF, vC] :=
    (((((vfKeep.refl A _).setv vOFF _ (Or.inl (by decide))).setv vEP _ (Or.inl (by decide))).setv
      vC _ (Or.inl (by decide))).setv vC _ (Or.inl (by decide))).setv vC _ (Or.inl (by decide))
  have hI0 : vfWI A A4 M0 M1 N0 N1 rb ab (count + n) e2 0 0 G :=
    ⟨N0, N1, M0, M1, le_rfl, le_rfl, by omega, hds4, fun a => by rw [if_neg (by omega)], hEP4,
      hOFF4, hC4, he, hk4, by simp⟩
  refine vfRC.seq0 (vf_loop (O := O) vC _ (count + n)
    (fun k t B => vfWI A B M0 M1 N0 N1 rb ab (count + n) e2 k t G)
    (fun k t B _ h => by obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hc, _⟩ := h; exact hc)
    (fun k hk t B h => vf_copy_step hW hrb hone hNt hwin hG hk hL1 hL2 h) 0 A4 hI0) ?_
  rintro t' A' ⟨s, hs, hts⟩
  exact vfRC.skip ⟨s, hs, by omega⟩

theorem vf_phase5 (hW : 3 ≤ W) {A : St W} {qb L pc : ℕ} {M0 M1 : BitVec W → BitVec W}
    {N0 N1 : ℕ} (hds : vfDS A M0 M1 N0 N1) (hqb : (A.v vQB).toInt = qb)
    (hep : (A.v vEP).toInt = (qb : ℤ) + L) (hone : A.v vONE = 1)
    (hpc : A.v vPC = BitVec.ofNat W pc) (hL : (qb : ℤ) + L + 1 < 2 ^ (W - 1)) :
    vfRC O (seqs [.setc vZ 0, .mov vT vQB, .sub vC vQB vEP,
      .loop vC (seqs [.eset vT vZ, .add vT vT vONE, .add vC vC vONE]), .add vPC vPC vONE]) A []
      (fun t A' => t ≤ 8 * L + 20 ∧ vfDS A' M0 M1 N0 N1 ∧
        (∀ j, A'.e j = if qb ≤ j ∧ j < qb + L then 0 else A.e j) ∧
        A'.v vPC = BitVec.ofNat W (pc + 1) ∧ vfKeep A A' [vZ, vT, vC, vPC] ∧ A'.a = A.a) := by
  have hone1 : (1 : BitVec W).toInt = 1 := vf_toInt_one (by omega)
  have hc0 := cC_0
  simp only [seqs]
  refine vfRC.step (HExec.setc vZ 0 A) ?_
  refine vfRC.step (HExec.mov vT vQB _) ?_
  refine vfRC.step (HExec.sub vC vQB vEP _) ?_
  set A1 := ((A.setv vZ (BitVec.ofInt W 0)).setv vT ((A.setv vZ (BitVec.ofInt W 0)).v vQB))
    with hA1
  set A2 := A1.setv vC (A1.v vQB - A1.v vEP) with hA2
  have hQB1 : A1.v vQB = A.v vQB := by
    simp (config := { decide := true }) only [hA1, St.setv_v, ↓reduceIte]
  have hEP1 : A1.v vEP = A.v vEP := by
    simp (config := { decide := true }) only [hA1, St.setv_v, ↓reduceIte]
  have hT2 : (A2.v vT).toInt = (qb : ℤ) + (0 : ℕ) := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte]; rw [hqb]; simp
  have hC2 : (A2.v vC).toInt = ((0 : ℕ) : ℤ) - L := by
    simp only [hA2, St.setv_v, ↓reduceIte]
    rw [hQB1, hEP1, vf_toInt_sub (by omega) (by rw [hqb, hep]; omega) (by rw [hqb, hep]; omega),
      hqb, hep]; push_cast; ring
  have hZ2 : A2.v vZ = BitVec.ofInt W 0 := by
    simp (config := { decide := true }) only [hA2, hA1, St.setv_v, ↓reduceIte]
  have hds2 : vfDS A2 M0 M1 N0 N1 :=
    (((hds.setv vZ _ (by decide) (by decide)).setv vT _ (by decide) (by decide)).setv vC _
      (by decide) (by decide))
  have hk2 : vfKeep A A2 [vZ, vT, vC] :=
    ((((vfKeep.refl A _).setv vZ _ (Or.inl (by decide))).setv vT _ (Or.inl (by decide))).setv
      vC _ (Or.inl (by decide)))
  refine vfRC.seq0 (vf_loop (O := O) vC _ L
    (fun k t B => vfDS B M0 M1 N0 N1 ∧ (B.v vT).toInt = (qb : ℤ) + k ∧
      (B.v vC).toInt = (k : ℤ) - L ∧ B.v vZ = BitVec.ofInt W 0 ∧
      (∀ j, B.e j = if qb ≤ j ∧ j < qb + k then 0 else A.e j) ∧ vfKeep A B [vZ, vT, vC] ∧
      B.a = A.a ∧ t ≤ k * 8)
    (fun k t B _ h => h.2.2.1) ?_ 0 A2 ⟨hds2, hT2, hC2, hZ2,
      fun j => by rw [if_neg (by omega)]; rfl, hk2, rfl, by simp⟩) ?_
  · intro k hk t B ⟨hdsB, hT, hC, hZ, he, hkB, haB, ht⟩
    have hONEB : B.v vONE = 1 := by rw [hkB.get vONE (by decide), hone]
    try simp only [seqs]
    refine vfRC.step (HExec.eset vT vZ B (by rw [hT]; omega)) ?_
    refine vfRC.step (HExec.add vT vT vONE _) ?_
    refine vfRC.step (HExec.add vC vC vONE _) (vfRC.skip ?_)
    have hnat : B.nat vT = qb + k := by unfold St.nat; rw [hT]; omega
    refine ⟨((hdsB.sete _ _).setv vT _ (by decide) (by decide)).setv vC _ (by decide)
      (by decide), ?_, ?_, ?_, ?_, ((hkB.sete _ _).setv vT _ (Or.inl (by decide))).setv vC _
      (Or.inl (by decide)), ?_, ?_⟩
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte]
      rw [hONEB, vf_toInt_add (by omega) (by rw [hT, hone1]; omega) (by rw [hT, hone1]; omega),
        hT, hone1]; push_cast; ring
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte]
      rw [hONEB, vf_toInt_add (by omega) (by rw [hC, hone1]; omega) (by rw [hC, hone1]; omega),
        hC, hone1]; push_cast; ring
    · simp (config := { decide := true }) only [St.setv_v, St.sete_v, ↓reduceIte]; exact hZ
    · intro j
      simp only [St.setv_e, St.sete_e, hnat, hZ]
      by_cases hj : j = qb + k
      · rw [if_pos hj, if_pos (by omega)]; simp
      · rw [if_neg hj, he j]
        by_cases hj2 : qb ≤ j ∧ j < qb + k
        · rw [if_pos hj2, if_pos (by omega)]
        · rw [if_neg hj2, if_neg (by omega)]
    · simp only [St.setv_a, St.sete_a]; exact haB
    · rw [Nat.add_mul, one_mul]; omega
  · rintro t3 B ⟨s, ⟨hdsB, -, -, -, he, hkB, haB, ht⟩, hts⟩
    have hPCB : B.v vPC = BitVec.ofNat W pc := by rw [hkB.get vPC (by decide), hpc]
    have hONEB : B.v vONE = 1 := by rw [hkB.get vONE (by decide), hone]
    refine vfRC.step (HExec.add vPC vPC vONE B) (vfRC.skip ?_)
    refine ⟨by omega, hdsB.setv vPC _ (by decide) (by decide), ?_, ?_,
      (hkB.sub (by decide)).setv vPC _ (Or.inl (by decide)), ?_⟩
    · intro j; simp only [St.setv_e]; exact he j
    · simp only [St.setv_v, ↓reduceIte]; rw [hPCB, hONEB, BitVec.ofNat_add]; rfl
    · simp only [St.setv_a]; exact haB

end ChenCapacityTerminals.Exact.HV.PCA


end

section
set_option autoImplicit false

namespace ChenCapacityTerminals.Exact.HV.PCA

open ChenCapacityTerminals.Exact ChenCapacityTerminals.Exact.HL TrulySubcubicAPSP

variable {W : ℕ}

theorem vf_readE_copy {e : ℕ → BitVec W} {m : ℤ → BitVec W} {req b : ℤ} {qb : ℕ}
    (hb : (m req).toInt = b)
    (he : ∀ j, qb ≤ j → j < qb + (4 + 3 * (m (b + 1)).toNat) →
      e j = m (b + ((j - qb : ℕ) : ℤ))) :
    readE e qb = readQuery m req := by
  have e0 : e qb = m b := by rw [he qb le_rfl (by omega)]; simp
  have ek : ∀ k : ℕ, k < 4 + 3 * (m (b + 1)).toNat → e (qb + k) = m (b + k) := by
    intro k hk; rw [he _ (by omega) (by omega)]; congr 2; omega
  have e1 : e (qb + 1) = m (b + 1) := by have := ek 1 (by omega); simpa using this
  have e2 : e (qb + 2) = m (b + 2) := by have := ek 2 (by omega); simpa using this
  have e3 : e (qb + 3) = m (b + 3) := by have := ek 3 (by omega); simpa using this
  have e4 : ∀ i, i < (m (b + 1)).toNat → e (qb + 4 + 3 * i) = m (b + 4 + 3 * (i : ℤ)) := by
    intro i hi; have := ek (4 + 3 * i) (by omega)
    rw [show qb + 4 + 3 * i = qb + (4 + 3 * i) by ring, this]; congr 1; push_cast; ring
  have e5 : ∀ i, i < (m (b + 1)).toNat → e (qb + 5 + 3 * i) = m (b + 5 + 3 * (i : ℤ)) := by
    intro i hi; have := ek (5 + 3 * i) (by omega)
    rw [show qb + 5 + 3 * i = qb + (5 + 3 * i) by ring, this]; congr 1; push_cast; ring
  have e6 : ∀ i, i < (m (b + 1)).toNat → e (qb + 6 + 3 * i) = m (b + 6 + 3 * (i : ℤ)) := by
    intro i hi; have := ek (6 + 3 * i) (by omega)
    rw [show qb + 6 + 3 * i = qb + (6 + 3 * i) by ring, this]; congr 1; push_cast; ring
  have hl : ∀ c : ℕ, (do let a ← List.range c; pure (a:ℤ) : List ℤ) =
      (List.range c).map (fun a : ℕ => (a:ℤ)) := by
    intro c; simp only [List.pure_def, List.bind_eq_flatMap]
    induction (List.range c) <;> simp_all
  unfold readE readQuery
  simp only [hb, e0, e1, e2, e3, hl, List.map_map, Function.comp_def]
  congr 2
  apply List.map_congr_left
  intro i hi
  rw [List.mem_range] at hi
  rw [e4 i hi, e5 i hi, e6 i hi]

theorem vf_writeAnswer_eq (m : ℤ → BitVec W) (e : ℕ → BitVec W) (rb : ℤ) (ab : ℕ)
    (Q : IntegerQuery) (Ans : IntegerAnswer) (a : ℤ) :
    writeAnswer m rb Q Ans a =
      if rb ≤ a ∧ a < rb + ((Q.graph.arcs.length + Q.graph.n : ℕ) : ℤ) then
        writeE e ab Q Ans (ab + (a - rb).toNat) else m a := by
  unfold writeAnswer writeE
  have hab : ab + (a - rb).toNat - ab = (a - rb).toNat := by omega
  by_cases h1 : rb ≤ a ∧ a < rb + Q.graph.arcs.length
  · rw [if_pos h1, if_pos (show rb ≤ a ∧ a < rb + ((Q.graph.arcs.length + Q.graph.n : ℕ) : ℤ) by
      push_cast; omega), if_pos (show ab ≤ ab + (a - rb).toNat ∧
        ab + (a - rb).toNat < ab + Q.graph.arcs.length by omega), hab]
  · rw [if_neg h1]
    by_cases h2 : rb + Q.graph.arcs.length ≤ a ∧ a < rb + Q.graph.arcs.length + Q.graph.n
    · rw [if_pos h2, if_pos (show rb ≤ a ∧ a < rb + ((Q.graph.arcs.length + Q.graph.n : ℕ) : ℤ) by
        push_cast; omega), if_neg (show ¬ (ab ≤ ab + (a - rb).toNat ∧
        ab + (a - rb).toNat < ab + Q.graph.arcs.length) by omega),
        if_pos (show ab + Q.graph.arcs.length ≤ ab + (a - rb).toNat ∧
        ab + (a - rb).toNat < ab + Q.graph.arcs.length + Q.graph.n by omega)]
      rw [show ab + (a - rb).toNat - ab - Q.graph.arcs.length =
        (a - rb - Q.graph.arcs.length).toNat by omega]
    · rw [if_neg h2, if_neg (show ¬ (rb ≤ a ∧ a < rb + ((Q.graph.arcs.length + Q.graph.n : ℕ) : ℤ))
        by push_cast; omega)]

end ChenCapacityTerminals.Exact.HV.PCA


end


