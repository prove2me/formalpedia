-- Prove2me | Definitions.hex_62.hex_93.Def_CB_15
-- name    : CB_15
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T03:46:32.898126+00:00
-- url     : https://prove2.me/theorems/629396f8-0da2-5567-aa0c-f54fe7ab4c6b
-- title:
--   Coordinating Boundaries library, part 15
-- statement:
--   Part of the formal library for the mission *Coordinating Boundaries: Improved Approximation Algorithms for Unweighted Non-Preemptive Throughput Maximization* (Tong–Xu). This unit concatenates the Lean modules `Solutions.BR.Coin`, `Solutions.BR.Det`, `Solutions.BR.Rand`, `Solutions.BR.RandTop` in dependency order (each in its own section). They provide the algorithmic components (polynomial-time list programs over Complexitylib encodings, the word-RAM bridge, LP solving, sampling and rounding lemmas) used in the proof of Theorem 1.1. It imports `Definitions.Def_CB_14`.
-- source:
--   Tong–Xu, Coordinating Boundaries (mission resources); modules listed in the description

import Mathlib
import Definitions.hex_4c.hex_2a.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_PolyTime
import Definitions.hex_39.hex_ac.Def_Complexitylib_0ebd467_Computability_Machines_Turing_MultiTape_Encodings_Pair
import Definitions.hex_69.hex_dc.Def_CB_14

section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM
def CHT (W : ℕ) (c : ℕ → Bool) (a : Code) (P Q : ℕ → (ℕ → ℤ) → Prop) (T : ℕ) : Prop :=
  ∀ m : MS, P m.coinsRead m.reg →
    ∃ m', Exec W c a m m' ∧ Q m'.coinsRead m'.reg ∧ m'.cost ≤ m.cost + T
namespace CHT
variable {W : ℕ} {c : ℕ → Bool}
theorem of_HT {a : Code} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : HT W a P Q T) (j : ℕ) :
    CHT W c a (fun i r => i = j ∧ P r) (fun i r => i = j ∧ Q r) T := by
  rintro m ⟨rfl, hP⟩
  obtain ⟨m', e, hQ, hc, hk⟩ := h c m hP
  exact ⟨m', e, ⟨hk, hQ⟩, hc⟩
theorem mono {a : Code} {P P' Q Q' : ℕ → (ℕ → ℤ) → Prop} {T T' : ℕ} (h : CHT W c a P Q T)
    (hP : ∀ j r, P' j r → P j r) (hQ : ∀ j r, Q j r → Q' j r) (hT : T ≤ T') : CHT W c a P' Q' T' := by
  intro m hm
  obtain ⟨m', e, hq, hc⟩ := h m (hP _ _ hm)
  exact ⟨m', e, hQ _ _ hq, by omega⟩
theorem seq {a b : Code} {P R Q : ℕ → (ℕ → ℤ) → Prop} {T1 T2 : ℕ} (h1 : CHT W c a P R T1)
    (h2 : CHT W c b R Q T2) : CHT W c (.seq a b) P Q (T1 + T2) := by
  intro m hm
  obtain ⟨m1, e1, r1, c1⟩ := h1 m hm
  obtain ⟨m2, e2, r2, c2⟩ := h2 m1 r1
  exact ⟨m2, .seq a b m m1 m2 e1 e2, r2, by omega⟩
theorem skip (P : ℕ → (ℕ → ℤ) → Prop) : CHT W c .skip P P 0 := fun m hm =>
  ⟨m, .skip m, hm, by omega⟩
theorem op (i : Instr) (hi : isBasic i = true)
    {P Q : ℕ → (ℕ → ℤ) → Prop}
    (h : ∀ m : MS, P m.coinsRead m.reg → (AllBnd W m.reg → AllBnd W (opApply c i m).reg) ∧
      Q (opApply c i m).coinsRead (opApply c i m).reg)
    (hcost : ∀ m : MS, (opApply c i m).cost = m.cost + 1) : CHT W c (.op i) P Q 1 := by
  intro m hm
  obtain ⟨h1, h2⟩ := h m hm
  exact ⟨opApply c i m, .op i m hi h1, h2, by rw [hcost]⟩
theorem loop {x y : ℕ} {body : Code} (Inv : ℕ → ℕ → (ℕ → ℤ) → Prop) {Tb : ℕ}
    (hstop : ∀ j r, Inv 0 j r → ¬ r x ≤ r y) (hgo : ∀ k j r, Inv (k + 1) j r → r x ≤ r y)
    (hbody : ∀ k, CHT W c body (Inv (k + 1)) (Inv k) Tb) :
    ∀ k, CHT W c (.loop x y body) (Inv k) (Inv 0) (k * (Tb + 2) + 2) := by
  intro k
  induction k with
  | zero =>
    intro m hm
    exact ⟨m.tick.tick, .loopF x y body m (hstop _ _ hm), hm, by simp [MS.tick]⟩
  | succ k ih =>
    intro m hm
    obtain ⟨m1, e1, r1, c1⟩ := hbody k m.tick hm
    obtain ⟨m2, e2, r2, c2⟩ := ih m1.tick r1
    refine ⟨m2, .loopT x y body m m1 m2 (hgo _ _ _ hm) e1 e2, r2, ?_⟩
    simp only [MS.tick] at c1 c2
    have : (k + 1) * (Tb + 2) = k * (Tb + 2) + Tb + 2 := by ring
    omega
end CHT
def vX : ℕ := 44
def vV2 : ℕ := 45
def vNC : ℕ := 46
def vCI : ℕ := 47
def coinBody : Code :=
  Code.ofList [.coin 0, .const 1 1, .add 0 0 1, .store vP 0, .add vP vP 1, .add vCI vCI 1]
def coinLoop : Code := .loop vCI vNC coinBody
def coinCode (b : Bool) : ℤ := if b then 2 else 1
def CInv (c : ℕ → Bool) (N Cb : ℕ) (r0 : ℕ → ℤ) (k j : ℕ) (r : ℕ → ℤ) : Prop :=
  k ≤ N ∧ j = N - k ∧ r vNC = N ∧ r vCI = ((N - k : ℕ) : ℤ) + 1 ∧ r vP = ((Cb + (N - k) : ℕ) : ℤ) ∧
    (∀ i, i < N - k → r (Cb + i) = coinCode (c i)) ∧
    ∀ a, 16 ≤ a → a ≠ vP → a ≠ vCI → (a < Cb ∨ Cb + (N - k) ≤ a) → r a = r0 a
theorem coinBody_cht {W : ℕ} (c : ℕ → Bool) (N Cb : ℕ) (r0 : ℕ → ℤ) (hCb : 50 ≤ Cb)
    (hW : Cb + N + 4 < 2 ^ W) (k : ℕ) :
    CHT W c coinBody (CInv c N Cb r0 (k + 1)) (CInv c N Cb r0 k) 6 := by
  intro m ⟨hk, hj, hNC, hCI, hP, hcells, hfr⟩
  have hP' : m.reg 41 = ((Cb + (N - (k + 1)) : ℕ) : ℤ) := hP
  have hCI' : m.reg 47 = ((N - (k + 1) : ℕ) : ℤ) + 1 := hCI
  have hb : ∀ (v : ℤ) (B : ℕ), B ≤ Cb + N + 4 → -(B : ℤ) ≤ v → v ≤ B → ∀ (r : ℕ → ℤ) (d : ℕ),
      AllBnd W r → AllBnd W (Function.update r d v) :=
    fun v B hB h1 h2 r d => StepsOK.val' W r d v B (by omega) h1 h2
  have hc01 : (0 : ℤ) ≤ (if c m.coinsRead then 1 else 0) ∧ (if c m.coinsRead then (1 : ℤ) else 0) ≤ 1 := by
    split_ifs <;> norm_num
  refine ⟨_, Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_) (Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_)
    (Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_) (Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_)
    (Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_) (Exec.seq _ _ _ _ _ (Exec.op _ _ rfl ?_)
    (Exec.skip _)))))), ?_, ?_⟩
  · intro h; exact hb _ 1 (by omega) (by omega) (by omega) _ _ h
  · intro h; exact hb _ 1 (by omega) (by norm_num) (by norm_num) _ _ h
  · intro h; simp only [opApply, MS.set, Function.update_apply] at h ⊢
    exact hb _ 2 (by omega) (by simp; omega) (by simp; omega) _ _ h
  · intro h; simp only [opApply, MS.set, Function.update_apply] at h ⊢
    exact hb _ 2 (by omega) (by simp; omega) (by simp; omega) _ _ h
  · intro h; simp only [opApply, MS.set, Function.update_apply] at h ⊢
    refine hb _ (Cb + N) (by omega) ?_ ?_ _ _ h <;> simp [vP, hP'] <;> omega
  · intro h; simp only [opApply, MS.set, Function.update_apply] at h ⊢
    refine hb _ (N + 1) (by omega) ?_ ?_ _ _ h <;> simp [vP, vCI, hCI'] <;> omega
  · set A := Cb + (N - (k + 1)) with hAd
    have hfin : ∀ a, a ≠ 0 → a ≠ 1 → a ≠ 41 → a ≠ 47 → a ≠ A →
        (opApply c (.add vCI vCI 1) (opApply c (.add vP vP 1) (opApply c (.store vP 0)
          (opApply c (.add 0 0 1) (opApply c (.const 1 1) (opApply c (.coin 0) m)))))).reg a = m.reg a := by
      intro a h0 h1 h41 h47 hA
      simp [opApply, MS.set, Function.update_apply, vP, vCI, h0, h1, h41, h47, hP', hA]
    have hA0 : A ≠ 0 := by omega
    have hA1 : A ≠ 1 := by omega
    have hA41 : A ≠ 41 := by omega
    have hA47 : A ≠ 47 := by omega
    have hA46 : A ≠ 46 := by omega
    refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [opApply, MS.set]; omega
    · rw [hfin vNC (by simp [vNC]) (by simp [vNC]) (by simp [vNC]) (by simp [vNC]) (by simp [vNC]; omega), hNC]
    · simp [opApply, MS.set, Function.update_apply, vP, vCI, hP', hCI', hA47.symm]
      omega
    · simp [opApply, MS.set, Function.update_apply, vP, vCI, hP', hA41.symm]
      omega
    · intro i hi
      by_cases hiA : i < N - (k + 1)
      · rw [hfin (Cb + i) (by omega) (by omega) (by omega) (by omega) (by omega)]; exact hcells i hiA
      · have hiA' : Cb + i = A := by omega
        rw [hiA']
        simp [opApply, MS.set, Function.update_apply, vP, vCI, hP', hA0, hA1, hA41, hA47, coinCode]
        have : m.coinsRead = i := by omega
        subst this
        split_ifs <;> norm_num
    · intro a h16 hP1 hC1 ha
      rw [hfin a (by omega) (by omega) (by simpa [vP] using hP1) (by simpa [vCI] using hC1) (by omega)]
      exact hfr a h16 hP1 hC1 (by omega)
  · simp only [opApply, MS.set]; omega
theorem coinLoop_cht {W : ℕ} (c : ℕ → Bool) (N Cb : ℕ) (r0 : ℕ → ℤ) (hCb : 50 ≤ Cb)
    (hW : Cb + N + 4 < 2 ^ W) :
    CHT W c coinLoop (CInv c N Cb r0 N) (CInv c N Cb r0 0) (N * (6 + 2) + 2) :=
  CHT.loop (CInv c N Cb r0)
    (fun j r ⟨_, _, hNC, hCI, _⟩ => by simp only [vCI, vNC] at hNC hCI ⊢; rw [hNC, hCI]; omega)
    (fun k j r ⟨hk, _, hNC, hCI, _⟩ => by simp only [vCI, vNC] at hNC hCI ⊢; rw [hNC, hCI]; omega)
    (fun k => coinBody_cht c N Cb r0 hCb hW k) N
end TM2RAM
end
section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def encFin : St := .asg vN (.sub (.sub (.v vP) (.v vIW)) (.c 1))
theorem length_encList_le (I : List ℤ) : (encList encIntBin I).length ≤ 3 * bitSize I := by
  induction I with
  | nil => simp
  | cons z I ih => rw [length_encList_cons]; simp only [bitSize, List.map_cons, List.sum_cons] at ih ⊢; omega
section det
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
noncomputable def detS (c d : ℕ) : St :=
  .seq (encSt false (2 * k + 102)) (.seq encFin (simTail e tm c d))
theorem detS_sht (c d : ℕ) (I out : List ℤ) (W : ℕ)
    (hcomp : tm.Computes (encList encIntBin I) (encList encIntBin out))
    (ht : ∃ u ≤ c * ((encList encIntBin I).length + 1) ^ d,
      (tm.runFrom (tm.initCfg (encList encIntBin I)) u).state = none)
    (hWe : inBase I.length + I.length + (2 * k + 102) + 8 + 2 * (encList encIntBin I).length +
      2 ^ (bitSize I + 1) < 2 ^ W)
    (hWt : 4 * 2 ^ tailE k c d (encList encIntBin I).length (inBase I.length + I.length + (2 * k + 102)) +
      4 * tailE k c d (encList encIntBin I).length (inBase I.length + I.length + (2 * k + 102)) + 64 +
      ((encList encIntBin I).length + 1) ^ d + c + m < 2 ^ W) :
    SHT W (detS e tm c d) (PreE I (inBase I.length)) (PostB W out)
      (encCost false (2 * k + 102) (bitSize I) I.length + (encFin.cost +
        tailCost e tm c d (encList encIntBin I).length (inBase I.length + I.length + (2 * k + 102)))) := by
  set w := encList encIntBin I with hw
  set IW := inBase I.length + I.length + (2 * k + 102) with hIW
  have hinB : inBase I.length = 16 * I.length + 64 := rfl
  have H1 := encSt_sht (W := W) false I (inBase I.length) (2 * k + 102) (by omega) hWe
  have H3 := simTail_sht (W := W) e tm c d w IW out (fun _ => True) (by omega) hcomp ht hWt
  have H2 : SHT W encFin (fun σ => ∃ σ0, PreE I (inBase I.length) σ0 ∧ EInv false IW I σ0 0 σ)
      (fun σ => σ vN = (w.length : ℤ) ∧ σ vIW = (IW : ℤ) ∧ WS0 IW w σ ∧ True) encFin.cost := by
    refine SHT.of_wp rfl (fun σ ⟨σ0, _, hE⟩ => ?_) le_rfl
    obtain ⟨m', hm', _, hWS, _⟩ := hE
    have htk : I.take m' = I := by rw [show m' = I.length by omega]; exact List.take_length
    rw [htk] at hWS
    simp only [WD, Bool.false_eq_true, if_false] at hWS
    obtain ⟨w1, w2, w3, w4, w5⟩ := hWS
    have hv : σ vP - σ vIW = (w.length : ℤ) + 1 := by rw [w1, w2]; push_cast; ring
    have h2 : 2 ^ (bitSize I + 1) ≥ 1 := Nat.one_le_two_pow
    simp only [encFin, wp, Ex.ok, Ex.eval, hv]
    refine ⟨by simp [vN], ⟨⟨by simp [vP], by simp [vIW], by omega⟩, by show 1 < 2 ^ W; omega, by omega⟩,
      ?_, ?_, ?_, trivial⟩
    · simp
    · rw [Function.update_of_ne (by simp [vN, vIW])]; exact w1
    · refine ⟨?_, wordAt_upd w4 _ _ (by simp [vN]; omega), fun a ha => ?_⟩
      · rw [Function.update_of_ne (by simp [vN]; omega)]; exact w3
      · rw [Function.update_of_ne (by simp [vN]; omega)]; exact w5 a ha
  exact H1.seq (H2.seq H3)
theorem tailE_mono {c d n n' IW IW' : ℕ} (h1 : n ≤ n') (h2 : IW ≤ IW') :
    tailE k c d n IW ≤ tailE k c d n' IW' := by
  unfold tailE; gcongr
theorem tailCost_mono {c d n n' IW IW' : ℕ} (h1 : n ≤ n') (h2 : IW ≤ IW') :
    tailCost e tm c d n IW ≤ tailCost e tm c d n' IW' := by
  have := tailE_mono (k := k) (c := c) (d := d) h1 h2
  unfold tailCost decCost frameCost; gcongr
end det
theorem encCost_mono {fr : Bool} {VB K K' L L' : ℕ} (h1 : K ≤ K') (h2 : L ≤ L') :
    encCost fr VB K L ≤ encCost fr VB K' L' := by
  unfold encCost encLoopCost intCost loopCost; gcongr
theorem emCost_le (n : ℕ) : emCost n ≤ 23 + 6 * n := by unfold emCost; omega
theorem proCost_le (n : ℕ) : proCost n ≤ 60 + 7 * n := by unfold proCost; omega
theorem eval_CX (A D x : ℕ) : (Polynomial.C A * (Polynomial.X + 1) ^ D).eval x = A * (x + 1) ^ D := by
  simp
theorem det_base (F : List ℤ → List ℤ)
    (hF : ComputableInPolyTime F (encList encIntBin) (encList encIntBin)) :
    ∃ (P : Program) (A D : ℕ), ∀ (I : List ℤ) (cs : ℕ → Bool) (B extra : ℕ),
      A * (bitSize I + 1) ^ D ≤ B →
      RunBounded P noOracle cs I B (Polynomial.C A * (Polynomial.X + 1) ^ D) extra ∧
        outputAfter P noOracle cs I B = F I := by
  obtain ⟨t, s, ht, -, k, Q, hQ, tm, htm⟩ := hF
  obtain ⟨c, d, hcd⟩ := Cslib.polynomiallyBounded_iff_le.mp ht
  set e := Finite.equivFin Q
  set m := Nat.card Q
  have hPB : PB (fun B => ((B + 8) * 2 ^ 55 + (20 * B + 66 + (2 * k + 102) +
      2 * (k * (c * (3 * B + 1) ^ d + 2)) + c * (3 * B + 1) ^ d) + 4 * B + (3 * B + 1) ^ d + c + m + 20) +
      (63 + 7 * B + (encCost false (2 * k + 102) B B + (encFin.cost +
        tailCost e tm c d (3 * B) (17 * B + 64 + (2 * k + 102)))) + 23 + 6 * (c * (3 * B + 1) ^ d))) := by
    simp only [encCost, encLoopCost, intCost, loopCost, tailCost, decCost, frameCost, tailE]
    repeat (first | (with_reducible exact PB.const _) | (with_reducible exact PB.id) |
      (with_reducible apply PB.add) | (with_reducible apply PB.mul) | (with_reducible apply PB.pow))
  obtain ⟨A, D, hAD⟩ := hPB.poly
  refine ⟨(mainCodeB (detS e tm c d)).compile 0, A, D, fun I cs B extra hB => ?_⟩
  set bs := bitSize I with hbs
  set w := encList encIntBin I with hw
  set n := w.length with hn
  set L := I.length with hLd
  have hL : L ≤ bs := length_le_bitSize I
  have hn3 : n ≤ 3 * bs := length_encList_le I
  have hinB : inBase L = 16 * L + 64 := rfl
  set W := (bs + 8) * 2 ^ 55 + (20 * bs + 66 + (2 * k + 102) +
      2 * (k * (c * (3 * bs + 1) ^ d + 2)) + c * (3 * bs + 1) ^ d) + 4 * bs + (3 * bs + 1) ^ d + c + m + 20
    with hWd
  have hA1 := hAD bs extra
  have hA0 := hAD bs 0
  rw [eval_CX] at hA1 hA0
  simp only [add_zero] at hA0
  have hcomp := (htm I).1
  have hrt := (htm I).2.1
  have hhalt := halted_of_runsInTime tm w hrt
  have htn := hcd n
  have ht' : ∃ u ≤ c * (n + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none := ⟨t n, htn, hhalt⟩
  have hpow : (n + 1) ^ d ≤ (3 * bs + 1) ^ d := Nat.pow_le_pow_left (by omega) d
  have hU : c * (n + 1) ^ d ≤ c * (3 * bs + 1) ^ d := Nat.mul_le_mul_left c hpow
  have hlenout : (encList encIntBin (F I)).length ≤ c * (n + 1) ^ d := by
    obtain ⟨u, _, hu⟩ := hcomp
    rw [← hu]
    rcases le_total u (t n) with h | h
    · exact le_trans (runFrom_bounds tm w u).2 (by omega)
    · rw [MultiTapeTM.runFrom_eq_of_halt tm _ h hhalt]
      exact le_trans (runFrom_bounds tm w (t n)).2 htn
  have hE : tailE k c d n (inBase L + L + (2 * k + 102)) ≤ 20 * bs + 66 + (2 * k + 102) +
      2 * (k * (c * (3 * bs + 1) ^ d + 2)) + c * (3 * bs + 1) ^ d := by
    unfold tailE
    have : k * (c * (n + 1) ^ d + 2) ≤ k * (c * (3 * bs + 1) ^ d + 2) := by gcongr
    omega
  have hWe : inBase L + L + (2 * k + 102) + 8 + 2 * n + 2 ^ (bs + 1) < 2 ^ W := by
    have a1 : inBase L + L + (2 * k + 102) + 8 + 2 * n < 2 ^ (inBase L + L + (2 * k + 102) + 8 + 2 * n) :=
      Nat.lt_two_pow_self
    have a2 : 2 ^ (bs + 1) < 2 ^ (bs + 2) := Nat.pow_lt_pow_right (by norm_num) (by omega)
    have a3 := pow_add_lt a1 a2
    have a4 : 2 ^ (inBase L + L + (2 * k + 102) + 8 + 2 * n + (bs + 2) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hWt : 4 * 2 ^ tailE k c d n (inBase L + L + (2 * k + 102)) +
      4 * tailE k c d n (inBase L + L + (2 * k + 102)) + 64 + (n + 1) ^ d + c + m < 2 ^ W := by
    set E := tailE k c d n (inBase L + L + (2 * k + 102))
    have b1 : E < 2 ^ E := Nat.lt_two_pow_self
    have b2 : 4 * 2 ^ E + 4 * E + 64 < 2 ^ (E + 7) := by
      have : 1 ≤ 2 ^ E := Nat.one_le_two_pow
      rw [pow_add]; omega
    have b3 : (3 * bs + 1) ^ d + c + m < 2 ^ ((3 * bs + 1) ^ d + c + m) := Nat.lt_two_pow_self
    have b4 := pow_add_lt b2 b3
    have b5 : 2 ^ (E + 7 + ((3 * bs + 1) ^ d + c + m) + 1) ≤ 2 ^ W :=
      Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hM : growL proPre (2 ^ (bs + 8)) < 2 ^ W := by
    have c1 := growL_le_pow proPre (2 ^ (bs + 8)) Nat.one_le_two_pow
    rw [length_proPre, ← pow_mul] at c1
    have hlt : (bs + 8) * 2 ^ 55 < W := by rw [hWd]; omega
    have c2 : 2 ^ ((bs + 8) * 2 ^ 55) < 2 ^ W := Nat.pow_lt_pow_right (by norm_num) hlt
    omega
  have hS := detS_sht e tm c d I (F I) W hcomp ht' hWe hWt
  have hWq : W ≤ (Polynomial.C (A : ℕ) * (Polynomial.X + 1) ^ D).eval (bs + extra) := by
    rw [eval_CX]; exact le_trans (Nat.le_add_right W _) hA1
  refine run_of_SHT _ I W _ (F I) cs B extra _ hM hWq hS ?_
  have d1 := encCost_mono (fr := false) (VB := 2 * k + 102) (le_refl bs) hL
  have d2 := tailCost_mono e tm (c := c) (d := d) hn3
    (show inBase L + L + (2 * k + 102) ≤ 17 * bs + 64 + (2 * k + 102) by omega)
  have d3 := emCost_le (F I).length
  have d4 := proCost_le L
  have d5 := length_le_encList (F I)
  show proCost L + 3 + (encCost false (2 * k + 102) bs L + (encFin.cost +
    tailCost e tm c d n (inBase L + L + (2 * k + 102)))) + emCost (F I).length ≤ B
  omega
end TM2RAM
end
section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def hornerSt (cs : List ℕ) : St :=
  sq (cs.map fun a : ℕ => St.asg vV2 (.add (.mul (.v vV2) (.v vX)) (.c ((a : ℕ) : ℤ))))
def hfold (x : ℕ) (v0 : ℕ) (cs : List ℕ) : ℕ := cs.foldl (fun v a => v * x + a) v0
theorem hfold_le (x : ℕ) : ∀ (cs : List ℕ) (v0 : ℕ),
    hfold x v0 cs ≤ (v0 + cs.sum) * (x + 1) ^ cs.length
  | [], v0 => by simp [hfold]
  | a :: cs, v0 => by
    have ih := hfold_le x cs (v0 * x + a)
    simp only [hfold, List.foldl_cons] at ih ⊢
    calc _ ≤ (v0 * x + a + cs.sum) * (x + 1) ^ cs.length := ih
      _ ≤ (v0 + (a :: cs).sum) * (x + 1) * (x + 1) ^ cs.length := by
          apply Nat.mul_le_mul_right; simp only [List.sum_cons]
          have : (v0 + (a + cs.sum)) * (x + 1) = v0 * x + a + cs.sum + (v0 + a * x + cs.sum * x) := by ring
          omega
      _ = _ := by simp [pow_succ]; ring
theorem hfold_range (x : ℕ) (f : ℕ → ℕ) : ∀ (n v0 : ℕ),
    hfold x v0 ((List.range n).reverse.map f) = v0 * x ^ n + ∑ i ∈ Finset.range n, f i * x ^ i
  | 0, v0 => by simp [hfold]
  | n + 1, v0 => by
    rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons]
    simp only [hfold, List.foldl_cons] at *
    have := hfold_range x f n (v0 * x + f n)
    simp only [hfold] at this
    rw [this, Finset.sum_range_succ]; ring
def rcs (r : Polynomial ℕ) : List ℕ := (List.range (r.natDegree + 1)).reverse.map r.coeff
theorem hfold_rcs (r : Polynomial ℕ) (x : ℕ) : hfold x 0 (rcs r) = r.eval x := by
  rw [rcs, hfold_range, Polynomial.eval_eq_sum_range]; simp
def rBound (r : Polynomial ℕ) (B : ℕ) : ℕ := (rcs r).sum * (B + 1) ^ (r.natDegree + 1)
theorem eval_le_rBound (r : Polynomial ℕ) (x : ℕ) : r.eval x ≤ rBound r x := by
  have := hfold_le x (rcs r) 0
  rw [hfold_rcs] at this
  simpa [rBound, rcs] using this
theorem horner_wp {W : ℕ} (x : ℕ) : ∀ (cs : List ℕ) (v0 : ℕ) (σ : ℕ → ℤ) (Q : (ℕ → ℤ) → Prop),
    σ vX = x → σ vV2 = v0 → (v0 + cs.sum) * (x + 1) ^ cs.length < 2 ^ W →
    (∀ σ', σ' vV2 = ((hfold x v0 cs : ℕ) : ℤ) → (∀ a, a ≠ vV2 → σ' a = σ a) → Q σ') →
    wp W (hornerSt cs) Q σ
  | [], v0, σ, Q, _, hV, _, hQ => by
    simp only [hornerSt, List.map_nil, sq, List.foldr_nil, wp]
    exact hQ σ (by simp [hfold, hV]) (fun _ _ => rfl)
  | a :: cs, v0, σ, Q, hX, hV, hW, hQ => by
    simp only [hornerSt, List.map_cons, sq, List.foldr_cons, wp]
    have hb : (v0 * x + a + cs.sum) * (x + 1) ^ cs.length ≤ (v0 + (a :: cs).sum) * (x + 1) ^ (a :: cs).length := by
      simp only [List.sum_cons, List.length_cons, pow_succ]
      have : v0 * x + a + cs.sum ≤ (v0 + (a + cs.sum)) * (x + 1) := by
        have : (v0 + (a + cs.sum)) * (x + 1) = v0 * x + a + cs.sum + (v0 + a * x + cs.sum * x) := by ring
        omega
      calc _ ≤ (v0 + (a + cs.sum)) * (x + 1) * (x + 1) ^ cs.length := Nat.mul_le_mul_right _ this
        _ = _ := by ring
    have h1 : 1 ≤ (x + 1) ^ cs.length := Nat.one_le_pow _ _ (by omega)
    have hvx : v0 * x + a ≤ (v0 * x + a + cs.sum) * (x + 1) ^ cs.length :=
      le_trans (by omega) (Nat.le_mul_of_pos_right _ h1)
    have hvx' : v0 * x ≤ v0 * x + a := by omega
    simp only [Ex.ok, Ex.eval, hX, hV]
    refine ⟨by simp [vV2], ⟨⟨⟨by simp [vV2], by simp [vX], ?_⟩, ?_, ?_⟩, ?_⟩⟩
    · have : ((v0 : ℤ) * (x : ℤ)).natAbs = v0 * x := by rw [← Nat.cast_mul, Int.natAbs_natCast]
      rw [this]; omega
    · simp only [Int.natAbs_natCast]; omega
    · have : ((v0 : ℤ) * (x : ℤ) + (a : ℤ)).natAbs = v0 * x + a := by
        rw [← Nat.cast_mul, ← Nat.cast_add, Int.natAbs_natCast]
      rw [this]; omega
    · refine horner_wp x cs (v0 * x + a) _ Q ?_ ?_ (by omega) (fun σ' h1 h2 => hQ σ' h1 (fun b hb => ?_))
      · rw [Function.update_of_ne (by simp [vX, vV2])]; exact hX
      · rw [Function.update_self]; push_cast; ring
      · rw [h2 b hb, Function.update_of_ne hb]
theorem length_encList_eq (I : List ℤ) :
    (encList encIntBin I).length = 2 * bitSize I + I.length := by
  induction I with
  | nil => simp [bitSize]
  | cons z I ih =>
    rw [length_encList_cons]; simp only [bitSize, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    omega
theorem frame_eq_WD (w : List Bool) : frame w = WD true w ++ WD false [false] := by
  simp [frame, WD]
theorem length_rcs (r : Polynomial ℕ) : (rcs r).length = r.natDegree + 1 := by simp [rcs]
def bsEx : Ex := .div (.sub (.div (.sub (.sub (.v vP) (.v vIW)) (.c 2)) (.c 2)) (.v 16)) (.c 2)
def S1b (r : Polynomial ℕ) : St :=
  .seq (emitS false (.c 1)) (.seq (.asg vX bsEx) (.seq (.asg vV2 (.c 0))
    (.seq (hornerSt (rcs r)) (.seq (.asg vNC (.v vV2)) (.asg vCI (.c 1))))))
def S1 (VB : ℕ) (r : Polynomial ℕ) : St := .seq (encSt true VB) (S1b r)
def Mid (I : List ℤ) (IW N : ℕ) (σ : ℕ → ℤ) : Prop :=
  WS IW (frame (encList encIntBin I)) σ ∧ σ vNC = N ∧ σ vCI = 1
theorem dok_hornerSt (cs : List ℕ) : (hornerSt cs).dok = true := by
  unfold hornerSt
  apply dok_sq
  intro s hs
  simp only [List.mem_map] at hs
  obtain ⟨a, _, rfl⟩ := hs
  rfl
theorem dok_S1b (r : Polynomial ℕ) : (S1b r).dok = true := by
  simp only [S1b, St.dok, dok_hornerSt, Bool.and_true, Bool.true_and]
  decide
theorem S1_sht {W : ℕ} (VB : ℕ) (r : Polynomial ℕ) (I : List ℤ) (hVB : 50 ≤ VB)
    (hWe : inBase I.length + I.length + VB + 8 + 2 * (encList encIntBin I).length +
      2 ^ (bitSize I + 1) < 2 ^ W)
    (hWr : rBound r (bitSize I) < 2 ^ W) :
    SHT W (S1 VB r) (PreE I (inBase I.length))
      (Mid I (inBase I.length + I.length + VB) (r.eval (bitSize I)))
      (encCost true VB (bitSize I) I.length + (S1b r).cost) := by
  set IW := inBase I.length + I.length + VB with hIW
  set n := (encList encIntBin I).length with hn
  set bs := bitSize I with hbs
  have hinB : inBase I.length = 16 * I.length + 64 := rfl
  have hn2 : n = 2 * bs + I.length := length_encList_eq I
  have hpos := Nat.one_le_two_pow (n := bs + 1)
  refine (encSt_sht (W := W) true I (inBase I.length) VB (by omega) hWe).seq
    (SHT.of_wp (dok_S1b r) (fun σ ⟨σ0, hP0, hE⟩ => ?_) le_rfl)
  obtain ⟨m', hm', _, hWS, hag⟩ := hE
  have htk : I.take m' = I := by rw [show m' = I.length by omega]; exact List.take_length
  rw [htk] at hWS
  have h16 : σ 16 = I.length := by
    rw [hag 16 (by omega) (by simp [vP]) (by simp [vJ]) (by simp [vZv]) (by simp [vA]) (by simp [vIW])]
    exact hP0.1
  have hlenWD : (WD true (encList encIntBin I)).length = 2 * n := by simp [WD]; omega
  simp only [S1b, wp]
  refine emitS_wp false (.c 1) false hWS (by omega) (by show 1 < 2 ^ W; omega) rfl
    (fun _ _ => ⟨by show 1 < 2 ^ W; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have h16' : σ1 16 = I.length := by rw [h1' 16 (by omega) (by simp [vP]), h16]
  obtain ⟨g1, g2, g3, g4, g5⟩ := h1
  have hlen1 : (WD true (encList encIntBin I) ++ WD false [false]).length = 2 * n + 1 := by
    rw [List.length_append, hlenWD]; simp [WD]
  rw [hlen1] at g2 g5
  have hv : σ1 vP - σ1 vIW - 2 = 2 * (n : ℤ) := by rw [g1, g2]; push_cast; ring
  have hbsE : Ex.eval σ1 bsEx = bs := by
    simp only [bsEx, Ex.eval, hv, h16']; omega
  have hokE : bsEx.ok W σ1 := by
    simp only [bsEx, Ex.ok, Ex.eval, h16', g1, g2]
    constructorm* _ ∧ _
    all_goals first | (simp [vP, vIW]; done) | (show 2 < 2 ^ W; omega) | (push_cast; omega) | omega
  refine ⟨by simp [vX], hokE, ?_⟩
  rw [hbsE]
  refine ⟨by simp [vV2], by show 0 < 2 ^ W; omega, ?_⟩
  refine horner_wp (W := W) bs (rcs r) 0 _ _ (by rw [Function.update_of_ne (by simp [vV2, vX])]; simp)
    (by simp [Ex.eval]) (by rw [length_rcs]; simpa [rBound] using hWr) (fun σ2 h2 h2' => ?_)
  rw [hfold_rcs] at h2
  have hev := eval_le_rBound r bs
  simp only [wp, Ex.ok, Ex.eval, h2]
  refine ⟨by simp [vNC], by simp [vV2], by simp [vCI], by show 1 < 2 ^ W; omega, ?_, ?_, ?_⟩
  · rw [frame_eq_WD]
    have hW1 : WS IW (WD true (encList encIntBin I) ++ WD false [false]) σ2 := by
      have hupd : ∀ a, a ≠ vV2 → a ≠ vX → σ2 a = σ1 a := fun a ha hb => by
        rw [h2' a ha, Function.update_of_ne ha, Function.update_of_ne hb]
      refine ⟨by rw [hupd vIW (by simp [vIW, vV2]) (by simp [vIW, vX]), g1], ?_, ?_, ?_, ?_⟩
      · rw [hupd vP (by simp [vP, vV2]) (by simp [vP, vX]), g2, hlen1]
      · rw [hupd IW (by simp [vV2]; omega) (by simp [vX]; omega), g3]
      · intro j hj; rw [hupd _ (by simp [vV2]; omega) (by simp [vX]; omega), g4 j hj]
      · intro a ha; rw [hlen1] at ha
        rw [hupd a (by simp [vV2]; omega) (by simp [vX]; omega), g5 a ha]
    exact WS_upd (WS_upd hW1 vNC _ (by simp [vNC]; omega) (by simp [vNC, vIW]) (by simp [vNC, vP]))
      vCI _ (by simp [vCI]; omega) (by simp [vCI, vIW]) (by simp [vCI, vP])
  · simp [vNC, vCI]
  · simp
theorem S1_shtS {W S : ℕ} (VB : ℕ) (r : Polynomial ℕ) (I : List ℤ) (inB : ℕ) (hVB : 50 ≤ VB)
    (hinB : 50 ≤ inB) (hS : ∀ z ∈ I, z.natAbs.size ≤ S)
    (hWe : inB + I.length + VB + 8 + 2 * (encList encIntBin I).length +
      2 ^ (S + 1) < 2 ^ W)
    (hWr : rBound r (bitSize I) < 2 ^ W) :
    SHT W (S1 VB r) (PreE I inB)
      (Mid I (inB + I.length + VB) (r.eval (bitSize I)))
      (encCost true VB S I.length + (S1b r).cost) := by
  set IW := inB + I.length + VB with hIW
  set n := (encList encIntBin I).length with hn
  set bs := bitSize I with hbs
  have hn2 : n = 2 * bs + I.length := length_encList_eq I
  have hpos := Nat.one_le_two_pow (n := bs + 1)
  have hposS := Nat.one_le_two_pow (n := S + 1)
  refine (encSt_shtS (W := W) true I inB VB (by omega) hS hWe).seq
    (SHT.of_wp (dok_S1b r) (fun σ ⟨σ0, hP0, hE⟩ => ?_) le_rfl)
  obtain ⟨m', hm', _, hWS, hag⟩ := hE
  have htk : I.take m' = I := by rw [show m' = I.length by omega]; exact List.take_length
  rw [htk] at hWS
  have h16 : σ 16 = I.length := by
    rw [hag 16 (by omega) (by simp [vP]) (by simp [vJ]) (by simp [vZv]) (by simp [vA]) (by simp [vIW])]
    exact hP0.1
  have hlenWD : (WD true (encList encIntBin I)).length = 2 * n := by simp [WD]; omega
  simp only [S1b, wp]
  refine emitS_wp false (.c 1) false hWS (by omega) (by show 1 < 2 ^ W; omega) rfl
    (fun _ _ => ⟨by show 1 < 2 ^ W; omega, rfl⟩) (by omega) _ (fun σ1 h1 h1' => ?_)
  have h16' : σ1 16 = I.length := by rw [h1' 16 (by omega) (by simp [vP]), h16]
  obtain ⟨g1, g2, g3, g4, g5⟩ := h1
  have hlen1 : (WD true (encList encIntBin I) ++ WD false [false]).length = 2 * n + 1 := by
    rw [List.length_append, hlenWD]; simp [WD]
  rw [hlen1] at g2 g5
  have hv : σ1 vP - σ1 vIW - 2 = 2 * (n : ℤ) := by rw [g1, g2]; push_cast; ring
  have hbsE : Ex.eval σ1 bsEx = bs := by
    simp only [bsEx, Ex.eval, hv, h16']; omega
  have hokE : bsEx.ok W σ1 := by
    simp only [bsEx, Ex.ok, Ex.eval, h16', g1, g2]
    constructorm* _ ∧ _
    all_goals first | (simp [vP, vIW]; done) | (show 2 < 2 ^ W; omega) | (push_cast; omega) | omega
  refine ⟨by simp [vX], hokE, ?_⟩
  rw [hbsE]
  refine ⟨by simp [vV2], by show 0 < 2 ^ W; omega, ?_⟩
  refine horner_wp (W := W) bs (rcs r) 0 _ _ (by rw [Function.update_of_ne (by simp [vV2, vX])]; simp)
    (by simp [Ex.eval]) (by rw [length_rcs]; simpa [rBound] using hWr) (fun σ2 h2 h2' => ?_)
  rw [hfold_rcs] at h2
  have hev := eval_le_rBound r bs
  simp only [wp, Ex.ok, Ex.eval, h2]
  refine ⟨by simp [vNC], by simp [vV2], by simp [vCI], by show 1 < 2 ^ W; omega, ?_, ?_, ?_⟩
  · rw [frame_eq_WD]
    have hW1 : WS IW (WD true (encList encIntBin I) ++ WD false [false]) σ2 := by
      have hupd : ∀ a, a ≠ vV2 → a ≠ vX → σ2 a = σ1 a := fun a ha hb => by
        rw [h2' a ha, Function.update_of_ne ha, Function.update_of_ne hb]
      refine ⟨by rw [hupd vIW (by simp [vIW, vV2]) (by simp [vIW, vX]), g1], ?_, ?_, ?_, ?_⟩
      · rw [hupd vP (by simp [vP, vV2]) (by simp [vP, vX]), g2, hlen1]
      · rw [hupd IW (by simp [vV2]; omega) (by simp [vX]; omega), g3]
      · intro j hj; rw [hupd _ (by simp [vV2]; omega) (by simp [vX]; omega), g4 j hj]
      · intro a ha; rw [hlen1] at ha
        rw [hupd a (by simp [vV2]; omega) (by simp [vX]; omega), g5 a ha]
    exact WS_upd (WS_upd hW1 vNC _ (by simp [vNC]; omega) (by simp [vNC, vIW]) (by simp [vNC, vP]))
      vCI _ (by simp [vCI]; omega) (by simp [vCI, vIW]) (by simp [vCI, vP])
  · simp [vNC, vCI]
  · simp
end TM2RAM
end
section
open Classical
namespace TM2RAM
open CongruencyTU KColoringFaster.RAM Turing Turing.MultiTapeTM
def Pre2 (w : List Bool) (IW : ℕ) (σ : ℕ → ℤ) : Prop :=
  σ vIW = IW ∧ σ vP = ((IW + 1 + w.length : ℕ) : ℤ) ∧ WS0 IW w σ
section rand
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
noncomputable def S2 (c d : ℕ) : St := .seq encFin (simTail e tm c d)
theorem S2_sht {W : ℕ} (c d : ℕ) (w : List Bool) (IW : ℕ) (out : List ℤ) (hIW : 102 + 2 * k ≤ IW)
    (hcomp : tm.Computes w (encList encIntBin out))
    (ht : ∃ u ≤ c * (w.length + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none)
    (hWt : 4 * 2 ^ tailE k c d w.length IW + 4 * tailE k c d w.length IW + 64 + (w.length + 1) ^ d +
      c + m < 2 ^ W) :
    SHT W (S2 e tm c d) (Pre2 w IW) (PostB W out) (encFin.cost + tailCost e tm c d w.length IW) := by
  have H3 := simTail_sht (W := W) e tm c d w IW out (fun _ => True) hIW hcomp ht hWt
  have hE : IW + w.length ≤ tailE k c d w.length IW := by unfold tailE; omega
  have hE2 : tailE k c d w.length IW < 2 ^ tailE k c d w.length IW := Nat.lt_two_pow_self
  refine SHT.seq (SHT.of_wp rfl (fun σ ⟨w1, w2, w3⟩ => ?_) le_rfl) H3
  have hv : σ vP - σ vIW = (w.length : ℤ) + 1 := by rw [w1, w2]; push_cast; ring
  simp only [encFin, wp, Ex.ok, Ex.eval, hv]
  refine ⟨by simp [vN], ⟨⟨by simp [vP], by simp [vIW], by omega⟩, by show 1 < 2 ^ W; omega, by omega⟩,
    ?_, ?_, ?_, trivial⟩
  · simp
  · rw [Function.update_of_ne (by simp [vN, vIW])]; exact w1
  · obtain ⟨z1, z2, z3⟩ := w3
    refine ⟨?_, wordAt_upd z2 _ _ (by simp [vN]; omega), fun a ha => ?_⟩
    · rw [Function.update_of_ne (by simp [vN]; omega)]; exact z1
    · rw [Function.update_of_ne (by simp [vN]; omega)]; exact z3 a ha
theorem S2_shtS {W Sz : ℕ} (c d : ℕ) (w : List Bool) (IW : ℕ) (out : List ℤ) (hIW : 102 + 2 * k ≤ IW) (hSL : ∀ z ∈ out, z.natAbs.size ≤ Sz)
    (hcomp : tm.Computes w (encList encIntBin out))
    (ht : ∃ u ≤ c * (w.length + 1) ^ d, (tm.runFrom (tm.initCfg w) u).state = none)
    (hWt : 4 * 2 ^ Sz + 4 * tailE k c d w.length IW + 64 + (w.length + 1) ^ d +
      c + m < 2 ^ W) :
    SHT W (S2 e tm c d) (Pre2 w IW) (PostB W out) (encFin.cost + tailCost e tm c d w.length IW) := by
  have H3 := simTail_shtS (W := W) e tm c d w IW out (fun _ => True) hIW hSL hcomp ht hWt
  have hE : IW + w.length ≤ tailE k c d w.length IW := by unfold tailE; omega
  have hE2 : tailE k c d w.length IW < 2 ^ tailE k c d w.length IW := Nat.lt_two_pow_self
  refine SHT.seq (SHT.of_wp rfl (fun σ ⟨w1, w2, w3⟩ => ?_) le_rfl) H3
  have hv : σ vP - σ vIW = (w.length : ℤ) + 1 := by rw [w1, w2]; push_cast; ring
  simp only [encFin, wp, Ex.ok, Ex.eval, hv]
  refine ⟨by simp [vN], ⟨⟨by simp [vP], by simp [vIW], by omega⟩, by show 1 < 2 ^ W; omega, by omega⟩,
    ?_, ?_, ?_, trivial⟩
  · simp
  · rw [Function.update_of_ne (by simp [vN, vIW])]; exact w1
  · obtain ⟨z1, z2, z3⟩ := w3
    refine ⟨?_, wordAt_upd z2 _ _ (by simp [vN]; omega), fun a ha => ?_⟩
    · rw [Function.update_of_ne (by simp [vN]; omega)]; exact z1
    · rw [Function.update_of_ne (by simp [vN]; omega)]; exact z3 a ha
noncomputable def mainCodeR (VB : ℕ) (r : Polynomial ℕ) (c d : ℕ) : Code :=
  .seq (.seq prologue (.seq (Code.ofList xferB) (S1 VB r).code))
    (.seq coinLoop (.seq (S2 e tm c d).code emit))
end rand
theorem xfer_ht (W : ℕ) (x : List ℤ) : HT W (Code.ofList xferB) (ProDone x) (PreE x (inBase x.length)) 3 := by
  apply HT.of_forall
  rintro r0 ⟨h10, h11, h12, hin, hz⟩
  have hb := HT.ops W xferB r0 (by simp [xferB, HT.isDet, isBasic])
    (by simp only [xferB, stepsOK_cons, stepsOK_nil, and_true]
        exact ⟨StepsOK.auto W _ _ (by simp), StepsOK.auto W _ _ (by simp),
          StepsOK.auto W _ _ (by simp)⟩)
  refine hb.post ?_
  rintro r rfl
  have hinB : inBase x.length = 16 * x.length + 64 := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h10]
  · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h11]
  · simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne, upd_eq, h12]
  · intro j hj
    simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne]
    exact hin j hj
  · intro a ha
    simp (disch := omega) only [xferB, regOps_cons, regOps_nil, HT.regOp, upd_ne]
    exact hz a ha
theorem HT_of_SHT {W : ℕ} {S : St} {P Q : (ℕ → ℤ) → Prop} {T : ℕ} (h : SHT W S P Q T) :
    HT W S.code P (fun r => ∃ σ', Q σ' ∧ A16 σ' r) T := by
  apply HT.of_forall
  intro r0 hr0
  exact (h r0 hr0).pre (fun r e j _ => by rw [e])
theorem coin_phase {W : ℕ} (c : ℕ → Bool) (I : List ℤ) (IW N : ℕ) (hIW : 50 ≤ IW)
    (hW : IW + 1 + (frame (encList encIntBin I)).length + N + 4 < 2 ^ W) :
    CHT W c coinLoop (fun j r => j = 0 ∧ ∃ σ', Mid I IW N σ' ∧ A16 σ' r)
      (fun j r => j = N ∧ Pre2 (frame (encList encIntBin I) ++ List.ofFn (fun i : Fin N => c i)) IW r)
      (N * (6 + 2) + 2) := by
  rintro m0 ⟨hj, σ', ⟨⟨g1, g2, g3, g4, g5⟩, h3, h4⟩, hA⟩
  set u := frame (encList encIntBin I) with hu
  set Cb := IW + 1 + u.length with hCb
  have hr : ∀ a, 16 ≤ a → m0.reg a = σ' a := fun a ha => (hA a ha).symm
  have hI : CInv c N Cb m0.reg N m0.coinsRead m0.reg := by
    refine ⟨le_rfl, by omega, ?_, ?_, ?_, fun i hi => by omega, fun a _ _ _ _ => rfl⟩
    · rw [hr vNC (by simp [vNC]), h3]
    · rw [hr vCI (by simp [vCI]), h4]; simp
    · rw [hr vP (by simp [vP]), g2]; simp [hCb]
  obtain ⟨m1, ex, ⟨_, hj1, _, _, hP1, hcells, hfr⟩, hc⟩ := coinLoop_cht c N Cb m0.reg (by omega) hW m0 hI
  refine ⟨m1, ex, ⟨by omega, ?_, ?_, ?_, ?_, ?_⟩, hc⟩
  · rw [hfr vIW (by simp [vIW]) (by simp [vIW, vP]) (by simp [vIW, vCI]) (Or.inl (by simp [vIW]; omega)),
      hr vIW (by simp [vIW]), g1]
  · rw [hP1]; simp [hCb]; omega
  · rw [hfr IW (by omega) (by simp [vP]; omega) (by simp [vCI]; omega) (Or.inl (by omega)),
      hr IW (by omega), g3]
  · rw [wordAt_append]
    refine ⟨fun j hj => ?_, fun j hj => ?_⟩
    · rw [hfr _ (by omega) (by simp [vP]; omega) (by simp [vCI]; omega) (Or.inl (by omega)),
        hr _ (by omega), g4 j hj]
    · simp only [List.length_ofFn] at hj
      rw [show IW + 1 + u.length + j = Cb + j by omega, hcells j (by omega)]
      simp only [List.getElem_ofFn]
      cases c j <;> rfl
  · intro a ha
    simp only [List.length_append, List.length_ofFn] at ha
    rw [hfr a (by omega) (by simp [vP]; omega) (by simp [vCI]; omega) (Or.inr (by omega)),
      hr a (by omega), g5 a (by omega)]
theorem emit_ht' (W : ℕ) (out : List ℤ) :
    HT W emit (fun r => ∃ σ', PostB W out σ' ∧ A16 σ' r) (EmPost out) (emCost out.length) := by
  refine (emit_ht out W).pre ?_
  rintro r ⟨σ', ⟨B, h19, hB, h16, hW, hBl, hbuf⟩, hA⟩
  refine ⟨B, by rw [← hA 19 (by omega), h19], hB, h16, hW, by rw [← hA B h16, hBl], fun i hi => ?_⟩
  rw [← hA (B + 1 + i) (by omega), hbuf i hi]
section rand
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
theorem run_rand (VB : ℕ) (r : Polynomial ℕ) (c d : ℕ) (I : List ℤ) (cs : ℕ → Bool)
    (W T1 T2 : ℕ) (out : List ℤ) (B extra : ℕ) (q : Polynomial ℕ) (hVB : 50 ≤ VB)
    (hM : growL proPre (2 ^ (bitSize I + 8)) < 2 ^ W)
    (hWq : W ≤ q.eval (bitSize I + extra))
    (h1 : SHT W (S1 VB r) (PreE I (inBase I.length))
      (Mid I (inBase I.length + I.length + VB) (r.eval (bitSize I))) T1)
    (hWc : inBase I.length + I.length + VB + 1 + (frame (encList encIntBin I)).length +
      r.eval (bitSize I) + 4 < 2 ^ W)
    (h2 : SHT W (S2 e tm c d) (Pre2 (frame (encList encIntBin I) ++
      List.ofFn (fun i : Fin (r.eval (bitSize I)) => cs i)) (inBase I.length + I.length + VB))
      (PostB W out) T2)
    (hB : proCost I.length + (3 + T1) + (r.eval (bitSize I) * (6 + 2) + 2 + (T2 + emCost out.length)) ≤ B) :
    RunBounded ((mainCodeR e tm VB r c d).compile 0) noOracle cs I B q extra ∧
      outputAfter ((mainCodeR e tm VB r c d).compile 0) noOracle cs I B = out := by
  have hinB : inBase I.length = 16 * I.length + 64 := rfl
  have C1 := CHT.of_HT (c := cs) ((prologue_any I W hM).seq ((xfer_ht W I).seq (HT_of_SHT h1))) 0
  have C2 := coin_phase (W := W) cs I (inBase I.length + I.length + VB) (r.eval (bitSize I)) (by omega) hWc
  have C3 := CHT.of_HT (c := cs) ((HT_of_SHT h2).seq (emit_ht' W out)) (r.eval (bitSize I))
  have Call := C1.seq (C2.seq C3)
  have hpre : InputAt I (initMS I).reg ∧ AbsLe (2 ^ (bitSize I + 8)) (initMS I).reg := by
    refine ⟨inputAt_init I, ?_⟩
    refine (absLe_of_allBnd (initMS_bnd I)).mono ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m', ex, ⟨_, hpost⟩, hcost⟩ := Call (initMS I) ⟨rfl, hpre⟩
  have hσW : bitSize I ≤ W := by
    have h2 : 2 ^ (bitSize I + 8) ≤ growL proPre (2 ^ (bitSize I + 8)) := le_growL _ _
    have h3 : 2 ^ (bitSize I + 8) < 2 ^ W := lt_of_le_of_lt h2 hM
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hc : m'.cost ≤ B := by
    have h0 : (initMS I).cost = 0 := rfl
    rw [h0] at hcost; omega
  obtain ⟨hrun, hout⟩ := exec_top ex noOracle B q extra hσW hWq hc
  refine ⟨hrun, ?_⟩
  unfold mainCodeR
  rw [hout]
  simp only [outputOf, MS.toSt]
  exact readBlock_of_emPost' _ _ hpost
end rand
section randP
variable {k : ℕ} {Q : Type} {m : ℕ} (e : Q ≃ Fin m) (tm : MultiTapeTM k Bool Q)
noncomputable def mainCodeP (VB : ℕ) (r : Polynomial ℕ) (c d : ℕ) (S0 : St) : Code :=
  .seq (.seq prologue (.seq (Code.ofList xferB) (St.seq S0 (S1 VB r)).code))
    (.seq coinLoop (.seq (S2 e tm c d).code emit))
theorem run_randP (VB : ℕ) (r : Polynomial ℕ) (c d : ℕ) (S0 : St) (x y : List ℤ) (cs : ℕ → Bool)
    (W T0 T1 T2 : ℕ) (out : List ℤ) (B extra : ℕ) (q : Polynomial ℕ) (hVB : 50 ≤ VB)
    (hM : growL proPre (2 ^ (bitSize x + 8)) < 2 ^ W)
    (hWq : W ≤ q.eval (bitSize x + extra))
    (h0 : SHT W S0 (PreE x (inBase x.length)) (PreE y (inBase x.length)) T0)
    (h1 : SHT W (S1 VB r) (PreE y (inBase x.length))
      (Mid y (inBase x.length + y.length + VB) (r.eval (bitSize y))) T1)
    (hWc : inBase x.length + y.length + VB + 1 + (frame (encList encIntBin y)).length +
      r.eval (bitSize y) + 4 < 2 ^ W)
    (h2 : SHT W (S2 e tm c d) (Pre2 (frame (encList encIntBin y) ++
      List.ofFn (fun i : Fin (r.eval (bitSize y)) => cs i)) (inBase x.length + y.length + VB))
      (PostB W out) T2)
    (hB : proCost x.length + (3 + (T0 + T1)) + (r.eval (bitSize y) * (6 + 2) + 2 + (T2 + emCost out.length)) ≤ B) :
    RunBounded ((mainCodeP e tm VB r c d S0).compile 0) noOracle cs x B q extra ∧
      outputAfter ((mainCodeP e tm VB r c d S0).compile 0) noOracle cs x B = out := by
  have hinB : inBase x.length = 16 * x.length + 64 := rfl
  have C1 := CHT.of_HT (c := cs) ((prologue_any x W hM).seq ((xfer_ht W x).seq (HT_of_SHT (h0.seq h1)))) 0
  have C2 := coin_phase (W := W) cs y (inBase x.length + y.length + VB) (r.eval (bitSize y)) (by omega) hWc
  have C3 := CHT.of_HT (c := cs) ((HT_of_SHT h2).seq (emit_ht' W out)) (r.eval (bitSize y))
  have Call := C1.seq (C2.seq C3)
  have hpre : InputAt x (initMS x).reg ∧ AbsLe (2 ^ (bitSize x + 8)) (initMS x).reg := by
    refine ⟨inputAt_init x, ?_⟩
    refine (absLe_of_allBnd (initMS_bnd x)).mono ?_
    exact Nat.pow_le_pow_right (by norm_num) (by omega)
  obtain ⟨m', ex, ⟨_, hpost⟩, hcost⟩ := Call (initMS x) ⟨rfl, hpre⟩
  have hσW : bitSize x ≤ W := by
    have h2 : 2 ^ (bitSize x + 8) ≤ growL proPre (2 ^ (bitSize x + 8)) := le_growL _ _
    have h3 : 2 ^ (bitSize x + 8) < 2 ^ W := lt_of_le_of_lt h2 hM
    have := (Nat.pow_lt_pow_iff_right (by norm_num : 1 < 2)).mp h3
    omega
  have hc : m'.cost ≤ B := by
    have h0 : (initMS x).cost = 0 := rfl
    rw [h0] at hcost; omega
  obtain ⟨hrun, hout⟩ := exec_top ex noOracle B q extra hσW hWq hc
  refine ⟨hrun, ?_⟩
  unfold mainCodeP
  rw [hout]
  simp only [outputOf, MS.toSt]
  exact readBlock_of_emPost' _ _ hpost
end randP
end TM2RAM
end


