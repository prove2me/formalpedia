-- Prove2me | solution 1 for QAdviceGoodCodes.lemma_5_7
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T19:32:14.248483+00:00
-- url     : https://prove2.me/submissions/db3a6cde-b8b2-493b-bec4-952400a84390

import Mathlib
import Definitions.hex_6c.hex_5f.Def_QAdviceGoodCodes_Fourier

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

open QAdviceGoodCodes

namespace QAFT

variable {F : Type} [Field F] [Fintype F] [DecidableEq F]

theorem ringChar_neZero : NeZero (ringChar F) := ⟨CharP.char_ne_zero_of_finite F (ringChar F)⟩

theorem chr_eq_std (x : F) :
    chr x = (@ZMod.stdAddChar (ringChar F) ringChar_neZero) (ftr x) := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

theorem ftr_add (x y : F) : ftr (x + y) = ftr x + ftr y := by
  unfold ftr
  simp only [map_add]

theorem ftr_zero : ftr (0 : F) = 0 := by
  unfold ftr
  simp only [map_zero]

theorem chr_add (x y : F) : chr (x + y) = chr x * chr y := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [chr_eq_std, chr_eq_std, chr_eq_std, ftr_add, AddChar.map_add_eq_mul]

theorem chr_zero : chr (0 : F) = 1 := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  rw [chr_eq_std, ftr_zero, AddChar.map_zero_eq_one]

theorem chr_mul_chr_neg (x : F) : chr x * chr (-x) = 1 := by
  rw [← chr_add, add_neg_cancel, chr_zero]

theorem chr_ne_zero (x : F) : chr x ≠ 0 := by
  intro h
  have := chr_mul_chr_neg x
  rw [h, zero_mul] at this
  exact zero_ne_one this

theorem exists_chr_ne_one : ∃ a : F, chr a ≠ 1 := by
  haveI := (ringChar_neZero : NeZero (ringChar F))
  letI : Algebra (ZMod (ringChar F)) F := ZMod.algebra F (ringChar F)
  obtain ⟨b, hb⟩ := FiniteField.trace_to_zmod_nondegenerate F (one_ne_zero (α := F))
  refine ⟨b, ?_⟩
  rw [chr_eq_std]
  intro h
  rw [← AddChar.map_zero_eq_one (ZMod.stdAddChar (N := ringChar F))] at h
  have h2 := ZMod.injective_stdAddChar h
  apply hb
  rw [one_mul]
  exact h2


variable {n s : ℕ}

theorem wdot_comm (x y : Word (Fin n) s F) : wdot x y = wdot y x := by
  unfold wdot; simp [mul_comm]

theorem wdot_add_left (x y z : Word (Fin n) s F) : wdot (x + y) z = wdot x z + wdot y z := by
  unfold wdot; simp [add_mul, Finset.sum_add_distrib]

theorem wdot_smul_left (a : F) (x z : Word (Fin n) s F) : wdot (a • x) z = a * wdot x z := by
  unfold wdot; simp [mul_assoc, Finset.mul_sum]

theorem wdot_neg_left (x z : Word (Fin n) s F) : wdot (-x) z = -wdot x z := by
  unfold wdot; simp [Finset.sum_neg_distrib]

theorem wdot_sub_left (x y z : Word (Fin n) s F) : wdot (x - y) z = wdot x z - wdot y z := by
  rw [sub_eq_add_neg, wdot_add_left, wdot_neg_left, ← sub_eq_add_neg]

theorem wdot_zero_left (z : Word (Fin n) s F) : wdot 0 z = 0 := by
  unfold wdot; simp

theorem ncard_eq_card_filter {α : Type} [Fintype α] (S : Set α) [DecidablePred (· ∈ S)] :
    S.ncard = (Finset.univ.filter (· ∈ S)).card := by
  rw [← Set.ncard_coe_finset]; congr; ext; simp

open Classical in
theorem sum_chr_mem (C : Submodule F (Word (Fin n) s F)) (z : Word (Fin n) s F) :
    ∑ x, (if x ∈ C then chr (wdot x z) else 0) =
      if z ∈ dual (C : Set (Word (Fin n) s F)) then ((C : Set (Word (Fin n) s F)).ncard : ℂ)
      else 0 := by
  split_ifs with hz
  · have : ∀ x, (if x ∈ C then chr (wdot x z) else 0) = if x ∈ C then (1 : ℂ) else 0 := by
      intro x
      split_ifs with hx
      · rw [wdot_comm, hz x hx, chr_zero]
      · rfl
    rw [Finset.sum_congr rfl (fun x _ => this x), Finset.sum_boole, ncard_eq_card_filter]
    rfl
  · have hz' : ∃ c ∈ C, wdot z c ≠ 0 := by
      by_contra h
      push_neg at h
      exact hz h
    obtain ⟨c, hc, hcz⟩ := hz'
    obtain ⟨a, ha⟩ := exists_chr_ne_one (F := F)
    set c' : Word (Fin n) s F := (a / wdot z c) • c with hc'def
    have hc' : c' ∈ C := C.smul_mem _ hc
    have hc'z : wdot c' z = a := by
      rw [hc'def, wdot_smul_left, wdot_comm c z, div_mul_cancel₀ _ hcz]
    set S := ∑ x, (if x ∈ C then chr (wdot x z) else 0) with hSdef
    have hS : S = S * chr a := by
      have h1 : ∑ x, (if x + c' ∈ C then chr (wdot (x + c') z) else 0) = S :=
        Fintype.sum_equiv (Equiv.addRight c') _ _ (fun x => rfl)
      have h2 : ∑ x, (if x + c' ∈ C then chr (wdot (x + c') z) else 0) = S * chr a := by
        rw [hSdef, Finset.sum_mul]
        refine Finset.sum_congr rfl (fun x _ => ?_)
        rw [C.add_mem_iff_left hc']
        split_ifs
        · rw [wdot_add_left, chr_add, hc'z]
        · rw [zero_mul]
      exact h1.symm.trans h2
    have h3 : S * (1 - chr a) = 0 := by
      rw [mul_sub, mul_one, ← hS, sub_self]
    rcases mul_eq_zero.mp h3 with h | h
    · exact h
    · exact absurd (sub_eq_zero.mp h).symm ha


theorem wdot_single (z : Word (Fin n) s F) (i : Fin n) (j : Fin s) :
    wdot z (Pi.single i (Pi.single j 1)) = z i j := by
  unfold wdot
  rw [Finset.sum_eq_single i]
  · rw [Finset.sum_eq_single j]
    · simp
    · intro b _ hb; simp [hb]
    · simp
  · intro b _ hb; simp [hb]
  · simp

theorem mem_dual_univ_iff (z : Word (Fin n) s F) :
    z ∈ dual ((⊤ : Submodule F (Word (Fin n) s F)) : Set (Word (Fin n) s F)) ↔ z = 0 := by
  constructor
  · intro h
    funext i j
    have := h (Pi.single i (Pi.single j 1)) (Submodule.mem_top)
    rw [wdot_single] at this
    simpa using this
  · rintro rfl c _
    exact wdot_zero_left c

open Classical in
theorem sum_chr_all (z : Word (Fin n) s F) :
    ∑ x, chr (wdot x z) =
      if z = 0 then (Fintype.card (Word (Fin n) s F) : ℂ) else 0 := by
  have h := sum_chr_mem (⊤ : Submodule F (Word (Fin n) s F)) z
  simp only [Submodule.mem_top, if_true] at h
  rw [h]
  by_cases hz : z = 0
  · rw [if_pos ((mem_dual_univ_iff z).mpr hz), if_pos hz]
    simp [Set.ncard_univ, Nat.card_eq_fintype_card]
  · rw [if_neg (fun h' => hz ((mem_dual_univ_iff z).mp h')), if_neg hz]

open Classical in
theorem sum_chr_all' (w : Word (Fin n) s F) :
    ∑ z, chr (wdot w z) =
      if w = 0 then (Fintype.card (Word (Fin n) s F) : ℂ) else 0 := by
  simp_rw [wdot_comm w]
  exact sum_chr_all w

open Classical in
theorem card_mul_card_dual (C : Submodule F (Word (Fin n) s F)) :
    ((C : Set (Word (Fin n) s F)).ncard : ℂ) * ((dual (C : Set (Word (Fin n) s F))).ncard : ℂ) =
      (Fintype.card (Word (Fin n) s F) : ℂ) := by
  have h1 : ∑ z, ∑ x, (if x ∈ C then chr (wdot x z) else 0) =
      ((C : Set (Word (Fin n) s F)).ncard : ℂ) * ((dual (C : Set (Word (Fin n) s F))).ncard : ℂ) := by
    simp_rw [sum_chr_mem C]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm,
      ncard_eq_card_filter (dual (C : Set (Word (Fin n) s F)))]
  have h2 : ∑ z, ∑ x, (if x ∈ C then chr (wdot x z) else 0) =
      (Fintype.card (Word (Fin n) s F) : ℂ) := by
    rw [Finset.sum_comm]
    have : ∀ x : Word (Fin n) s F, (∑ z, (if x ∈ C then chr (wdot x z) else 0)) =
        if x = 0 then (Fintype.card (Word (Fin n) s F) : ℂ) else 0 := by
      intro x
      by_cases hx : x ∈ C
      · simp only [hx, if_true]
        simp_rw [wdot_comm x]
        exact sum_chr_all x
      · simp only [hx, if_false, Finset.sum_const_zero]
        rw [if_neg]
        rintro rfl
        exact hx C.zero_mem
    simp_rw [this]
    simp
  rw [← h1, h2]

theorem sqrtN_inv_mul_self :
    ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
      ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ =
      ((Fintype.card (Word (Fin n) s F) : ℂ))⁻¹ := by
  rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (Nat.cast_nonneg _)]
  push_cast
  rfl

open Classical in
theorem invFourier_fourier (f : Word (Fin n) s F → ℂ) : invFourier (QAdviceGoodCodes.fourier f) = f := by
  funext x
  unfold invFourier QAdviceGoodCodes.fourier
  have hNpos : (Fintype.card (Word (Fin n) s F) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Word (Fin n) s F)).ne'
  have step : ∑ z, ((((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
        ∑ y, f y * chr (wdot y z)) * chr (-(wdot x z))) =
      ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
        ∑ y, f y * ∑ z, chr (wdot (y - x) z) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
    rw [wdot_sub_left, sub_eq_add_neg, chr_add]
    ring
  rw [step, ← mul_assoc, sqrtN_inv_mul_self]
  simp_rw [sum_chr_all', sub_eq_zero]
  rw [Finset.sum_eq_single x]
  · rw [if_pos rfl]; field_simp
  · intro b _ hb; rw [if_neg hb, mul_zero]
  · simp

open Classical in
theorem fourier_invFourier (g : Word (Fin n) s F → ℂ) : QAdviceGoodCodes.fourier (invFourier g) = g := by
  funext x
  unfold invFourier QAdviceGoodCodes.fourier
  have hNpos : (Fintype.card (Word (Fin n) s F) : ℂ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := Word (Fin n) s F)).ne'
  have step : ∑ z, ((((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
        ∑ y, g y * chr (-(wdot z y))) * chr (wdot z x)) =
      ((Real.sqrt (Fintype.card (Word (Fin n) s F)) : ℝ) : ℂ)⁻¹ *
        ∑ y, g y * ∑ z, chr (wdot (x - y) z) := by
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun y _ => Finset.sum_congr rfl (fun z _ => ?_))
    rw [wdot_sub_left, wdot_comm x z, wdot_comm y z, sub_eq_add_neg, chr_add]
    ring
  rw [step, ← mul_assoc, sqrtN_inv_mul_self]
  simp_rw [sum_chr_all', sub_eq_zero]
  rw [Finset.sum_eq_single x]
  · rw [if_pos rfl]; field_simp
  · intro b _ hb; rw [if_neg (Ne.symm hb), mul_zero]
  · simp


theorem ncard_pos_of_zero_mem (S : Set (Word (Fin n) s F)) (h : (0 : Word (Fin n) s F) ∈ S) :
    0 < S.ncard :=
  (Set.ncard_pos (Set.toFinite S)).mpr ⟨0, h⟩

theorem zero_mem_dual (S : Set (Word (Fin n) s F)) : (0 : Word (Fin n) s F) ∈ dual S :=
  fun c _ => wdot_zero_left c

open Classical in
theorem fourier_codeInd (C : Submodule F (Word (Fin n) s F)) :
    QAdviceGoodCodes.fourier (codeInd (C : Set (Word (Fin n) s F))) =
      codeInd (dual (C : Set (Word (Fin n) s F))) := by
  funext z
  have hc := ncard_pos_of_zero_mem (C : Set (Word (Fin n) s F)) C.zero_mem
  have hd := ncard_pos_of_zero_mem _ (zero_mem_dual (C : Set (Word (Fin n) s F)))
  have hcd := card_mul_card_dual C
  set c := (C : Set (Word (Fin n) s F)).ncard with hcdef
  set d := (dual (C : Set (Word (Fin n) s F))).ncard with hddef
  set N := Fintype.card (Word (Fin n) s F) with hNdef
  have hcdN : (c : ℝ) * d = N := by exact_mod_cast hcd
  unfold QAdviceGoodCodes.fourier codeInd
  have hpt : ∀ x : Word (Fin n) s F,
      (if x ∈ (C : Set (Word (Fin n) s F)) then ((Real.sqrt (c : ℝ) : ℝ) : ℂ)⁻¹ else 0) *
        chr (wdot x z) =
      ((Real.sqrt (c : ℝ) : ℝ) : ℂ)⁻¹ * (if x ∈ C then chr (wdot x z) else 0) := by
    intro x
    by_cases hx : x ∈ C
    · rw [if_pos (show x ∈ (C : Set (Word (Fin n) s F)) from hx), if_pos hx]
    · rw [if_neg (show x ∉ (C : Set (Word (Fin n) s F)) from hx), if_neg hx]; ring
  rw [Finset.sum_congr rfl (fun x _ => hpt x), ← Finset.mul_sum, sum_chr_mem C]
  by_cases hz : z ∈ dual (C : Set (Word (Fin n) s F))
  · rw [if_pos hz, if_pos hz]
    have key : (Real.sqrt (N : ℝ))⁻¹ * ((Real.sqrt (c : ℝ))⁻¹ * (c : ℝ)) =
        (Real.sqrt (d : ℝ))⁻¹ := by
      have hc' : (0 : ℝ) < c := by exact_mod_cast hc
      have hd' : (0 : ℝ) < d := by exact_mod_cast hd
      rw [← hcdN, Real.sqrt_mul hc'.le, mul_inv]
      have hsc : Real.sqrt (c : ℝ) * Real.sqrt (c : ℝ) = c := Real.mul_self_sqrt hc'.le
      have hsc0 : Real.sqrt (c : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hc').ne'
      have hsd0 : Real.sqrt (d : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hd').ne'
      field_simp
      rw [Real.sq_sqrt hc'.le]
    have := congrArg (fun r : ℝ => (r : ℂ)) key
    push_cast at this
    exact this
  · rw [if_neg hz, if_neg hz, mul_zero, mul_zero]

end QAFT

open QAFT in
theorem solution {F : Type} [Field F] [Fintype F] [DecidableEq F] {n s : ℕ} (hs : 1 ≤ s)
    (C : Submodule F (Word (Fin n) s F)) (f : Word (Fin n) s F → ℂ) :
    f = codeInd (C : Set (Word (Fin n) s F)) ↔
      QAdviceGoodCodes.fourier f = codeInd (dual (C : Set (Word (Fin n) s F))) := by
  constructor
  · rintro rfl
    exact fourier_codeInd C
  · intro h
    rw [← invFourier_fourier f, h, ← fourier_codeInd C, invFourier_fourier]
