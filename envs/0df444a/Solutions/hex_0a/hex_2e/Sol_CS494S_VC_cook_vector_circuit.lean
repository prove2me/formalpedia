-- Prove2me | solution 1 for CS494S.VC.cook_vector_circuit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T13:30:23.930932+00:00
-- url     : https://prove2.me/submissions/3be185b6-7783-41e3-8b3b-2147fadfadf1

import Mathlib
import Definitions.hex_40.hex_d6.Def_CS494S_VCDefs
set_option autoImplicit false
namespace CS494S
namespace VC
variable (C : VC)
variable {C}
theorem stepI_frame (σ : ℤ) (L : ℕ) (ρ : Regs) (r : RN) (h : RN.lvl r ≠ L) :
    C.stepI σ L ρ r = ρ r := by
  cases r with
  | out ℓ' i s => simp only [RN.lvl] at h; simp [stepI, h]
  | hlp => rfl
theorem stepV_frame (σ : ℤ) (L : ℕ) (ρ : Regs) (r : RN) (h : RN.lvl r ≠ L) :
    C.stepV σ L ρ r = ρ r := by
  cases r with
  | out ℓ' i s => simp only [RN.lvl] at h; simp [stepV, h]
  | hlp => rfl
theorem stepIII_frame (σ : ℤ) (L : ℕ) (ρ : Regs) (r : RN) (h : RN.lvl r ≠ L) :
    C.stepIII σ L ρ r = ρ r := by
  cases r with
  | out => rfl
  | hlp ℓ' i v s => simp only [RN.lvl] at h; simp [stepIII, h]
theorem stepIn_frame (σ : ℤ) (iv : ℕ → ℕ → Bool) (ρ : Regs) (r : RN) (h : RN.lvl r ≠ 0) :
    C.stepIn σ iv ρ r = ρ r := by
  cases r with
  | out ℓ' i s => simp only [RN.lvl] at h; simp [stepIn, h]
  | hlp => rfl
theorem rcount_congr {ρ ρ' : Regs} (L i s : ℕ)
    (h : ∀ j t, ρ (.out (L - 1) j t) = ρ' (.out (L - 1) j t)) :
    C.rcount ρ L i s = C.rcount ρ' L i s := by
  unfold rcount
  refine Finset.sum_congr rfl (fun k _ => ?_)
  unfold edgeReg
  split <;> simp only [h]
theorem idx_congr {ρ ρ' : Regs} (L i s : ℕ)
    (h : ∀ j t, ρ (.out (L - 1) j t) = ρ' (.out (L - 1) j t)) :
    C.idx ρ L i s = C.idx ρ' L i s := by
  unfold idx; rw [rcount_congr L i s h]
def Agree (M : ℕ) (ρ ρ' : Regs) : Prop := ∀ r, RN.lvl r ≤ M → ρ r = ρ' r
theorem idx_agree {M L : ℕ} (hL : L ≤ M) {ρ ρ' : Regs} (h : Agree M ρ ρ') (i s : ℕ) :
    C.idx ρ L i s = C.idx ρ' L i s :=
  idx_congr L i s (fun j t => h (.out (L - 1) j t) (by simp [RN.lvl]; omega))
theorem stepI_local {M L : ℕ} (hL : L ≤ M) (σ : ℤ) {ρ ρ' : Regs} (h : Agree M ρ ρ') :
    Agree M (C.stepI σ L ρ) (C.stepI σ L ρ') := by
  intro r hr
  cases r with
  | hlp => exact h _ hr
  | out ℓ' i s =>
    simp only [stepI]
    rw [idx_agree hL h, h (.out ℓ' i s) hr, h (.hlp L i _ s) (by simp [RN.lvl]; omega)]
theorem stepV_local {M L : ℕ} (hL : L ≤ M) (σ : ℤ) {ρ ρ' : Regs} (h : Agree M ρ ρ') :
    Agree M (C.stepV σ L ρ) (C.stepV σ L ρ') := by
  intro r hr
  cases r with
  | hlp => exact h _ hr
  | out ℓ' i s =>
    simp only [stepV]
    rw [idx_agree hL h, h (.out ℓ' i s) hr, h (.hlp L i _ s) (by simp [RN.lvl]; omega)]
theorem stepIII_local {M L : ℕ} (hL : L ≤ M) (σ : ℤ) {ρ ρ' : Regs} (h : Agree M ρ ρ') :
    Agree M (C.stepIII σ L ρ) (C.stepIII σ L ρ') := by
  intro r hr
  cases r with
  | out => exact h _ hr
  | hlp ℓ' i v s =>
    simp only [stepIII]
    rw [idx_agree hL h, h (.hlp ℓ' i v s) hr]
theorem stepIn_local {M : ℕ} (σ : ℤ) (iv : ℕ → ℕ → Bool) {ρ ρ' : Regs} (h : Agree M ρ ρ') :
    Agree M (C.stepIn σ iv ρ) (C.stepIn σ iv ρ') := by
  intro r hr
  cases r with
  | hlp => exact h _ hr
  | out ℓ' i s => simp only [stepIn]; rw [h (.out ℓ' i s) hr]
theorem cookA_local (iv : ℕ → ℕ → Bool) : ∀ (ℓ : ℕ) (b : Bool) (M : ℕ), ℓ ≤ M →
    ∀ ρ ρ' : Regs, Agree M ρ ρ' → Agree M (C.cookA iv ℓ b ρ) (C.cookA iv ℓ b ρ') := by
  intro ℓ
  induction ℓ with
  | zero =>
    intro b M _ ρ ρ' h
    cases b <;> exact stepIn_local _ iv h
  | succ ℓ ih =>
    intro b M hM ρ ρ' h
    cases b
    · simp only [cookA]
      exact stepV_local hM _ (ih _ _ (by omega) _ _ (stepIII_local hM _
        (ih _ _ (by omega) _ _ (stepI_local hM _ h))))
    · simp only [cookA]
      exact stepI_local hM _ (ih _ _ (by omega) _ _ (stepIII_local hM _
        (ih _ _ (by omega) _ _ (stepV_local hM _ h))))
theorem stepI_cancel {L : ℕ} (hL : 1 ≤ L) {σ σ' : ℤ} (hs : σ + σ' = 0) (ρ : Regs) :
    C.stepI σ' L (C.stepI σ L ρ) = ρ := by
  have hσ : σ' = -σ := by omega
  subst hσ
  funext r
  cases r with
  | hlp => rfl
  | out ℓ' i s =>
    have hg : C.idx (C.stepI σ L ρ) L i s = C.idx ρ L i s :=
      idx_congr L i s (fun j t => stepI_frame σ L ρ _ (by simp [RN.lvl]; omega))
    simp only [stepI, hg]
    split_ifs <;> ring
theorem stepV_cancel {L : ℕ} (hL : 1 ≤ L) {σ σ' : ℤ} (hs : σ + σ' = 0) (ρ : Regs) :
    C.stepV σ' L (C.stepV σ L ρ) = ρ := by
  have hσ : σ' = -σ := by omega
  subst hσ
  funext r
  cases r with
  | hlp => rfl
  | out ℓ' i s =>
    have hg : C.idx (C.stepV σ L ρ) L i s = C.idx ρ L i s :=
      idx_congr L i s (fun j t => stepV_frame σ L ρ _ (by simp [RN.lvl]; omega))
    simp only [stepV, hg]
    split_ifs <;> ring
theorem stepIII_cancel {L : ℕ} (hL : 1 ≤ L) {σ σ' : ℤ} (hs : σ + σ' = 0) (ρ : Regs) :
    C.stepIII σ' L (C.stepIII σ L ρ) = ρ := by
  have hσ : σ' = -σ := by omega
  subst hσ
  funext r
  cases r with
  | out => rfl
  | hlp ℓ' i v s =>
    have hg : C.idx (C.stepIII σ L ρ) L i s = C.idx ρ L i s :=
      idx_congr L i s (fun j t => rfl)
    simp only [stepIII, hg]
    split_ifs <;> ring
theorem stepIn_cancel (iv : ℕ → ℕ → Bool) {σ σ' : ℤ} (hs : σ + σ' = 0) (ρ : Regs) :
    C.stepIn σ' iv (C.stepIn σ iv ρ) = ρ := by
  have hσ : σ' = -σ := by omega
  subst hσ
  funext r
  cases r with
  | hlp => rfl
  | out ℓ' i s =>
    simp only [stepIn]
    split_ifs <;> ring
variable (C)
theorem cookA_inv (iv : ℕ → ℕ → Bool) (ℓ : ℕ) (ρ : Regs) :
    C.cookA iv ℓ true (C.cookA iv ℓ false ρ) = ρ ∧ C.cookA iv ℓ false (C.cookA iv ℓ true ρ) = ρ := by
  induction ℓ generalizing ρ with
  | zero =>
    exact ⟨stepIn_cancel iv (by norm_num) ρ, stepIn_cancel iv (by norm_num) ρ⟩
  | succ ℓ ih =>
    constructor
    · simp only [cookA]
      rw [stepV_cancel (by omega) (by norm_num), (ih _).2, stepIII_cancel (by omega) (by norm_num),
        (ih _).1, stepI_cancel (by omega) (by norm_num)]
    · simp only [cookA]
      rw [stepI_cancel (by omega) (by norm_num), (ih _).2, stepIII_cancel (by omega) (by norm_num),
        (ih _).1, stepV_cancel (by omega) (by norm_num)]
theorem cookA_above (iv : ℕ → ℕ → Bool) (ℓ : ℕ) (dir : Bool) (ρ : Regs) (r : RN)
    (hr : ℓ < RN.lvl r) : C.cookA iv ℓ dir ρ r = ρ r := by
  induction ℓ generalizing dir ρ with
  | zero => cases dir <;> exact stepIn_frame _ iv ρ r (by omega)
  | succ ℓ ih =>
    cases dir
    · simp only [cookA]
      rw [stepV_frame _ _ _ _ (by omega), ih _ _ (by omega), stepIII_frame _ _ _ _ (by omega),
        ih _ _ (by omega), stepI_frame _ _ _ _ (by omega)]
    · simp only [cookA]
      rw [stepI_frame _ _ _ _ (by omega), ih _ _ (by omega), stepIII_frame _ _ _ _ (by omega),
        ih _ _ (by omega), stepV_frame _ _ _ _ (by omega)]
theorem cookA_below (iv : ℕ → ℕ → Bool) (ℓ : ℕ) (dir : Bool) (ρ : Regs) (r : RN)
    (hr : RN.lvl r < ℓ) : C.cookA iv ℓ dir ρ r = ρ r := by
  cases ℓ with
  | zero => omega
  | succ ℓ =>
    have hIII : ∀ (σ : ℤ) (X : Regs), Agree ℓ (C.stepIII σ (ℓ + 1) X) X :=
      fun σ X r' hr' => stepIII_frame _ _ _ _ (by omega)
    cases dir
    · simp only [cookA]
      rw [stepV_frame _ _ _ _ (by omega)]
      have := cookA_local (C := C) iv ℓ true ℓ le_rfl _ _ (hIII 1 (C.cookA iv ℓ false (C.stepI 1 (ℓ + 1) ρ)))
      rw [this r (by omega), (cookA_inv C iv ℓ _).1, stepI_frame _ _ _ _ (by omega)]
    · simp only [cookA]
      rw [stepI_frame _ _ _ _ (by omega)]
      have := cookA_local (C := C) iv ℓ true ℓ le_rfl _ _
        (hIII (-1) (C.cookA iv ℓ false (C.stepV (-1) (ℓ + 1) ρ)))
      rw [this r (by omega), (cookA_inv C iv ℓ _).1, stepV_frame _ _ _ _ (by omega)]
theorem idx_shift (R c : ℤ) (m : ℕ) (hm : 0 < m) (hc : 0 ≤ c) :
    ((((R + c) % (m : ℤ)).toNat + m - (R % (m : ℤ)).toNat) % m) = (c.toNat % m) := by
  have hm' : (0 : ℤ) < m := by exact_mod_cast hm
  have h1 := Int.emod_nonneg R hm'.ne'
  have h2 := Int.emod_lt_of_pos R hm'
  have h3 := Int.emod_nonneg (R + c) hm'.ne'
  have h4 := Int.emod_lt_of_pos (R + c) hm'
  have e1 := Int.emod_def R m
  have e2 := Int.emod_def (R + c) m
  apply Int.natCast_inj.mp
  have hle : (R % (m : ℤ)).toNat ≤ ((R + c) % (m : ℤ)).toNat + m := by omega
  rw [Int.natCast_mod, Int.natCast_mod, Nat.cast_sub hle, Nat.cast_add,
    Int.toNat_of_nonneg h1, Int.toNat_of_nonneg h3, Int.toNat_of_nonneg hc]
  have : (R + c) % m + m - R % m = c + m * (R / m - (R + c) / m + 1) := by linarith
  rw [this, Int.add_mul_emod_self_left]
theorem edgeReg_shift (hC : C.WF) (iv : ℕ → ℕ → Bool) (ℓ i k s : ℕ) (hℓ : ℓ + 1 ≤ C.depth)
    (hi : i < C.size (ℓ + 1)) (hk : k < C.fanin (ℓ + 1) i) (hs : s < C.lanes (ℓ + 1) i)
    (ρ ρ' : Regs)
    (h : ∀ j t, ρ' (.out ℓ j t) =
      ρ (.out ℓ j t) + (if C.Live ℓ j t && C.valAt iv ℓ j t then 1 else 0)) :
    C.edgeReg ρ' (ℓ + 1) (C.src (ℓ + 1) i k) (C.sel (ℓ + 1) i k) s =
      C.edgeReg ρ (ℓ + 1) (C.src (ℓ + 1) i k) (C.sel (ℓ + 1) i k) s +
        (C.edgeVal (C.vec ℓ (C.src (ℓ + 1) i k)) (C.valAt iv ℓ (C.src (ℓ + 1) i k))
          (C.sel (ℓ + 1) i k) s : ℤ) := by
  obtain ⟨-, -, hW⟩ := hC (ℓ + 1) (by omega) hℓ i hi
  obtain ⟨hj, hsel⟩ := hW k hk
  simp only [Nat.add_sub_cancel] at hj hsel
  set j := C.src (ℓ + 1) i k
  have hb : ∀ b : Bool, ((b.toNat : ℕ) : ℤ) = if b then 1 else 0 := by intro b; cases b <;> rfl
  have hlive : ∀ t, t < C.lanes ℓ j → C.Live ℓ j t = true := by
    intro t ht; simp [Live, hj, ht]
  unfold edgeReg edgeVal
  simp only [Nat.add_sub_cancel]
  revert hsel
  cases C.sel (ℓ + 1) i k with
  | al =>
    intro hsel
    by_cases hv : C.vec ℓ j = true
    · have hvi := hsel hv
      have hs' : s < C.lanes ℓ j := by simp [lanes, hvi] at hs; simp [lanes, hv, hs]
      simp only [hv, if_true, h, hlive s hs', Bool.true_and, hb]
    · have h0 : 0 < C.lanes ℓ j := by simp [lanes, hv]
      simp only [hv, Bool.false_eq_true, if_false, h, hlive 0 h0, Bool.true_and, hb]
  | sum =>
    intro _
    by_cases hv : C.vec ℓ j = true
    · simp only [hv, if_true, h, Finset.sum_add_distrib]
      push_cast
      congr 1
      refine Finset.sum_congr rfl (fun t ht => ?_)
      rw [Finset.mem_range] at ht
      rw [hlive t (by simp [lanes, hv, ht]), Bool.true_and, hb]
    · have h0 : 0 < C.lanes ℓ j := by simp [lanes, hv]
      simp only [hv, Bool.false_eq_true, if_false, h, hlive 0 h0, Bool.true_and, hb]
  | lane t =>
    intro hsel
    have ht : t < C.lanes ℓ j := by simp [lanes, hsel.1, hsel.2]
    simp only [h, hlive t ht, Bool.true_and, hb]
theorem rcount_shift (hC : C.WF) (iv : ℕ → ℕ → Bool) (ℓ i s : ℕ) (hℓ : ℓ + 1 ≤ C.depth)
    (hi : i < C.size (ℓ + 1)) (hs : s < C.lanes (ℓ + 1) i) (ρ ρ' : Regs)
    (h : ∀ j t, ρ' (.out ℓ j t) =
      ρ (.out ℓ j t) + (if C.Live ℓ j t && C.valAt iv ℓ j t then 1 else 0)) :
    C.rcount ρ' (ℓ + 1) i s = C.rcount ρ (ℓ + 1) i s + (C.count (C.valAt iv ℓ) (ℓ + 1) i s : ℤ) := by
  unfold rcount count
  push_cast
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  rw [Finset.mem_range] at hk
  rw [edgeReg_shift C hC iv ℓ i k s hℓ hi hk hs ρ ρ' h]
theorem cookA_out (hC : C.WF) (iv : ℕ → ℕ → Bool) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth) (ρ : Regs)
    (i s : ℕ) :
    C.cookA iv ℓ false ρ (.out ℓ i s) =
      ρ (.out ℓ i s) + (if C.Live ℓ i s && C.valAt iv ℓ i s then 1 else 0) := by
  induction ℓ generalizing ρ i s with
  | zero =>
    simp only [cookA, stepIn, valAt]
    by_cases hL : C.Live 0 i s = true
    · simp [hL]
    · simp [hL]
  | succ ℓ ih =>
    simp only [cookA]
    set ρ1 := C.stepI 1 (ℓ + 1) ρ
    set ρ2 := C.cookA iv ℓ false ρ1
    set ρ3 := C.stepIII 1 (ℓ + 1) ρ2
    set ρ4 := C.cookA iv ℓ true ρ3
    have h2 : ∀ j t, ρ2 (.out ℓ j t) =
        ρ1 (.out ℓ j t) + (if C.Live ℓ j t && C.valAt iv ℓ j t then 1 else 0) :=
      fun j t => ih (by omega) ρ1 j t
    have hA : Agree ℓ ρ3 ρ2 := fun r hr => stepIII_frame _ _ _ _ (by omega)
    have h4 : ∀ j t, ρ4 (.out ℓ j t) = ρ (.out ℓ j t) := by
      intro j t
      have := cookA_local (C := C) iv ℓ true ℓ le_rfl _ _ hA (.out ℓ j t) (by simp [RN.lvl])
      show C.cookA iv ℓ true ρ3 (.out ℓ j t) = _
      rw [this, (cookA_inv C iv ℓ ρ1).1]
      exact stepI_frame _ _ _ _ (by simp [RN.lvl])
    have hidx4 : C.idx ρ4 (ℓ + 1) i s = C.idx ρ (ℓ + 1) i s :=
      idx_congr _ i s (fun j t => by simpa using h4 j t)
    have hidx1 : C.idx ρ1 (ℓ + 1) i s = C.idx ρ (ℓ + 1) i s :=
      idx_congr _ i s (fun j t => stepI_frame _ _ _ _ (by simp [RN.lvl]))
    have hout4 : ρ4 (.out (ℓ + 1) i s) = ρ1 (.out (ℓ + 1) i s) := by
      change C.cookA iv ℓ true ρ3 _ = _
      rw [cookA_above C iv ℓ true ρ3 _ (by simp [RN.lvl])]
      exact cookA_above C iv ℓ false ρ1 _ (by simp [RN.lvl])
    have hhlp4 : ∀ v, ρ4 (.hlp (ℓ + 1) i v s) = ρ3 (.hlp (ℓ + 1) i v s) :=
      fun v => cookA_above C iv ℓ true ρ3 _ (by simp [RN.lvl])
    have hhlp2 : ∀ v, ρ2 (.hlp (ℓ + 1) i v s) = ρ (.hlp (ℓ + 1) i v s) :=
      fun v => cookA_above C iv ℓ false ρ1 _ (by simp [RN.lvl])
    simp only [stepV]
    by_cases hL : C.Live (ℓ + 1) i s = true
    · simp only [true_and, hL, if_true, Bool.true_and]
      rw [hout4, hidx4, hhlp4]
      have hi : i < C.size (ℓ + 1) := by simp [Live] at hL; exact hL.1
      have hs : s < C.lanes (ℓ + 1) i := by simp [Live] at hL; exact hL.2
      obtain ⟨hmd, -, -⟩ := hC (ℓ + 1) (by omega) hℓ i hi
      have hlt : C.idx ρ (ℓ + 1) i s < C.md (ℓ + 1) i := by
        unfold idx
        have hm' : (0 : ℤ) < C.md (ℓ + 1) i := by exact_mod_cast hmd
        have := Int.emod_lt_of_pos (C.rcount ρ (ℓ + 1) i s) hm'
        have := Int.emod_nonneg (C.rcount ρ (ℓ + 1) i s) hm'.ne'
        omega
      simp only [ρ3, stepIII, true_and, hL, hlt, if_true, and_self]
      rw [hhlp2]
      simp only [ρ1, stepI, true_and, hL, and_self, if_true]
      try rw [hidx1]
      have hr2 := rcount_shift C hC iv ℓ i s hℓ hi hs ρ1 ρ2 h2
      have hr1 : C.rcount ρ1 (ℓ + 1) i s = C.rcount ρ (ℓ + 1) i s :=
        rcount_congr _ i s (fun j t => stepI_frame _ _ _ _ (by simp [RN.lvl]))
      have hshift : (C.idx ρ2 (ℓ + 1) i s + C.md (ℓ + 1) i - C.idx ρ (ℓ + 1) i s) % C.md (ℓ + 1) i =
          C.count (C.valAt iv ℓ) (ℓ + 1) i s % C.md (ℓ + 1) i := by
        unfold idx
        rw [hr2, hr1, idx_shift _ _ _ hmd (by positivity)]
        simp
      rw [hshift]
      simp only [valAt]
      by_cases hv : C.tbl (ℓ + 1) i (C.count (C.valAt iv ℓ) (ℓ + 1) i s % C.md (ℓ + 1) i) = true
      · simp only [hv, Bool.true_and, if_true]; ring
      · simp only [hv, Bool.false_eq_true, Bool.true_and, if_false]; simp
    · have hL' : C.Live (ℓ + 1) i s = false := by simpa using hL
      simp only [hL', Bool.false_eq_true, and_false, if_false, Bool.false_and]
      rw [hout4]
      simp only [ρ1, stepI, hL', Bool.false_eq_true, and_false, if_false]
      ring
end VC
end CS494S
open CS494S in
theorem solution (C : VC) (hC : C.WF) (iv : ℕ → ℕ → Bool) (ℓ : ℕ) (hℓ : ℓ ≤ C.depth)
    (ρ : Regs) :
    C.cookA iv ℓ true (C.cookA iv ℓ false ρ) = ρ ∧
    ∀ i s, C.cookA iv ℓ false ρ (.out ℓ i s) =
      ρ (.out ℓ i s) + (if C.Live ℓ i s && C.valAt iv ℓ i s then 1 else 0) :=
  ⟨(VC.cookA_inv C iv ℓ ρ).1, fun i s => VC.cookA_out C hC iv ℓ hℓ ρ i s⟩
