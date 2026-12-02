-- Prove2me | solution 1 for HodgeComputer.FourPlusTwoResidual.Proof.globalOneForm_theta_coboundary
-- status  : ACCEPTED   (prove)
-- author  : @benediamond
-- created : 2026-12-02T16:09:00.483379+00:00
-- url     : https://prove2.me/submissions/65df863f-92e0-4615-a08f-9452a71bf885

import Definitions.hex_d2.hex_bc.Def_HodgeComputerFPT_GlobalOneForm_Theta

set_option autoImplicit false

noncomputable section

universe u

namespace FptGlobalOneForm

section ThetaCoboundaryProof

open FptCechOmegaLift

private lemma eps5_perm_comp (σ : Equiv.Perm (Fin 5)) (y : Fin 5 → Fin 5) :
    eps5 (σ ∘ y) = (Equiv.Perm.sign σ : ℤ) * eps5 y := by
  unfold eps5
  by_cases h : Function.Bijective y
  · have hσ : Function.Bijective (σ ∘ y) := σ.bijective.comp h
    simp only [hσ, h, ↓reduceDIte]
    have heq : Equiv.ofBijective (σ ∘ y) hσ = σ * Equiv.ofBijective y h := by
      ext i; rfl
    rw [heq, map_mul, Units.val_mul]
  · have hσ : ¬ Function.Bijective (σ ∘ y) := fun hb => by
      have : Function.Bijective (σ.symm ∘ (σ ∘ y)) := σ.symm.bijective.comp hb
      have heq : σ.symm ∘ (σ ∘ y) = y := by funext i; simp
      rw [heq] at this
      exact h this
    simp only [hσ, h, ↓reduceDIte, mul_zero]

private lemma eps5_swap01_fin5 (m i j a b : Fin 5) :
    let σ := Equiv.swap (0 : Fin 5) 1
    eps5 ![m, σ i, σ j, a, b] = -eps5 ![σ m, i, j, σ a, σ b] := by
  intro σ
  have hcomp : ![σ m, i, j, σ a, σ b] = σ ∘ ![m, σ i, σ j, a, b] := by
    funext k; fin_cases k <;> simp [σ]
  have hsign : (Equiv.Perm.sign σ : ℤ) = -1 := by
    rw [Equiv.Perm.sign_swap (by decide : (0 : Fin 5) ≠ 1)]; rfl
  rw [hcomp, eps5_perm_comp, hsign]; ring

private def sgn5 (u v : Fin 5) : ℤ :=
  if u < v then 1 else if v < u then -1 else 0

private lemma sgn5_swap (u v : Fin 5) : sgn5 v u = -sgn5 u v := by
  unfold sgn5
  rcases lt_trichotomy u v with h | rfl | h
  · simp [h, not_lt.mpr h.le]
  · simp
  · simp [h, not_lt.mpr h.le]

private def eps5Calc (y : Fin 5 → Fin 5) : ℤ :=
  sgn5 (y 0) (y 1) * sgn5 (y 0) (y 2) * sgn5 (y 0) (y 3) * sgn5 (y 0) (y 4) *
  sgn5 (y 1) (y 2) * sgn5 (y 1) (y 3) * sgn5 (y 1) (y 4) *
  sgn5 (y 2) (y 3) * sgn5 (y 2) (y 4) *
  sgn5 (y 3) (y 4)

private lemma eps5Calc_swap_lt (y : Fin 5 → Fin 5) {a b : Fin 5} (hab : a < b) :
    eps5Calc (y ∘ Equiv.swap a b) = -eps5Calc y := by
  fin_cases a <;> fin_cases b <;> try (exfalso; revert hab; decide)
  all_goals
    simp only [eps5Calc, Function.comp_apply, Equiv.swap_apply_def, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte]
    simp only [sgn5_swap (y 1) (y 0), sgn5_swap (y 2) (y 0), sgn5_swap (y 3) (y 0),
      sgn5_swap (y 4) (y 0), sgn5_swap (y 2) (y 1), sgn5_swap (y 3) (y 1),
      sgn5_swap (y 4) (y 1), sgn5_swap (y 3) (y 2), sgn5_swap (y 4) (y 2),
      sgn5_swap (y 4) (y 3)]
    ring

private lemma eps5Calc_swap (y : Fin 5 → Fin 5) {a b : Fin 5} (hab : a ≠ b) :
    eps5Calc (y ∘ Equiv.swap a b) = -eps5Calc y := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact eps5Calc_swap_lt y hlt
  · rw [Equiv.swap_comm]; exact eps5Calc_swap_lt y hgt

private lemma eps5Calc_eq_zero_of_eq (y : Fin 5 → Fin 5) {a b : Fin 5} (hab : a ≠ b) (hy : y a = y b) :
    eps5Calc y = 0 := by
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · fin_cases a <;> fin_cases b <;> try (exfalso; revert hlt; decide)
    all_goals
      dsimp only at hy
      simp only [Fin.reduceFinMk] at hy
      simp only [eps5Calc, hy, sgn5, lt_irrefl, ↓reduceIte, mul_zero, zero_mul]
  · fin_cases a <;> fin_cases b <;> try (exfalso; revert hgt; decide)
    all_goals
      dsimp only at hy
      simp only [Fin.reduceFinMk] at hy
      simp only [eps5Calc, hy, sgn5, lt_irrefl, ↓reduceIte, mul_zero, zero_mul]

private lemma eps5_eq_eps5Calc (y : Fin 5 → Fin 5) : eps5 y = eps5Calc y := by
  by_cases hb : Function.Bijective y
  · let σ : Equiv.Perm (Fin 5) := Equiv.ofBijective y hb
    have hy : y = (σ : Fin 5 → Fin 5) := rfl
    rw [hy]
    induction σ using Equiv.Perm.swap_induction_on with
    | one =>
      have h1 : eps5 (1 : Equiv.Perm (Fin 5)) = 1 := by
        unfold eps5
        have hbi : Function.Bijective (1 : Equiv.Perm (Fin 5)) := Equiv.bijective _
        rw [dif_pos hbi]
        have heq : Equiv.ofBijective (1 : Equiv.Perm (Fin 5)) hbi = 1 := by ext i; rfl
        rw [heq, map_one]; rfl
      have h2 : eps5Calc (1 : Equiv.Perm (Fin 5)) = 1 := by decide
      rw [h1, h2]
    | swap_mul f a b hab ih =>
      have hcomp : ((Equiv.swap a b * f : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) =
          (Equiv.swap a b : Equiv.Perm (Fin 5)) ∘ (f : Fin 5 → Fin 5) := rfl
      have hcomp' : ((f * Equiv.swap (f.symm a) (f.symm b) : Equiv.Perm (Fin 5)) : Fin 5 → Fin 5) =
          (f : Fin 5 → Fin 5) ∘ Equiv.swap (f.symm a) (f.symm b) := rfl
      have hne' : f.symm a ≠ f.symm b := fun h => hab (f.symm.injective h)
      have heq_perm : (Equiv.swap a b * f : Equiv.Perm (Fin 5)) = f * Equiv.swap (f.symm a) (f.symm b) := by
        ext i; simp only [Equiv.Perm.coe_mul, Function.comp_apply]
        by_cases hia : f i = a
        · have : i = f.symm a := by rw [← hia, Equiv.symm_apply_apply]
          subst this; simp [Equiv.apply_symm_apply]
        · by_cases hib : f i = b
          · have : i = f.symm b := by rw [← hib, Equiv.symm_apply_apply]
            subst this; simp [Equiv.apply_symm_apply]
          · have h1 : i ≠ f.symm a := fun h => hia (by rw [h, Equiv.apply_symm_apply])
            have h2 : i ≠ f.symm b := fun h => hib (by rw [h, Equiv.apply_symm_apply])
            rw [Equiv.swap_apply_of_ne_of_ne hia hib, Equiv.swap_apply_of_ne_of_ne h1 h2]
      rw [heq_perm, hcomp', eps5_swap _ hne', eps5Calc_swap _ hne', ih]
  · have hnotinj : ¬ Function.Injective y := fun hinj =>
      hb (Finite.injective_iff_bijective.mp hinj)
    rw [eps5_of_not_injective hnotinj]
    have hex : ∃ a b : Fin 5, a ≠ b ∧ y a = y b := by
      by_contra hall; push Not at hall
      exact hnotinj fun a b hab => by_contra fun hne => hall a b hne hab
    obtain ⟨a, b, hab, hyab⟩ := hex
    exact (eps5Calc_eq_zero_of_eq y hab hyab).symm

/-- Swapping coordinates `0 ↔ 1` (both of weight 1) negates `ThetaForm`. -/
theorem ThetaForm_swap01 {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A) (i j : Fin 5) :
    let σ := Equiv.swap (0 : Fin 5) 1
    ThetaForm (z ∘ σ) (ω ∘ σ) (σ i) (σ j) = -ThetaForm z ω i j := by
  intro σ
  have hwt : ∀ m : Fin 5, wt5 (σ m) = wt5 m := fun m => by fin_cases m <;> decide
  have hanti : ∀ u v : KaehlerDifferential K A,
      ExteriorAlgebra.ι A u * ExteriorAlgebra.ι A v = -(ExteriorAlgebra.ι A v * ExteriorAlgebra.ι A u) := by
    intro u v
    have h := ExteriorAlgebra.ι_sq_zero (R := A) (u + v)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have hcoeff : ∀ a b : Fin 5,
      (∑ m : Fin 5, (wt5 m : A) * z (σ m) * (eps5 ![m, σ i, σ j, a, b] : A)) =
        -(∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, σ a, σ b] : A)) := by
    intro a b
    rw [← Equiv.sum_comp σ (fun m => (wt5 m : A) * z m * (eps5 ![m, i, j, σ a, σ b] : A)),
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [eps5_swap01_fin5 m i j a b, hwt m, Int.cast_neg, mul_neg]
  apply Subtype.ext
  rw [Submodule.coe_neg, ThetaForm, ThetaForm, sumPairs_val, sumPairs_val]
  simp only [Function.comp_apply, hcoeff]
  have h01 : σ 0 = 1 := by decide
  have h10 : σ 1 = 0 := by decide
  have h22 : σ 2 = 2 := by decide
  have h33 : σ 3 = 3 := by decide
  have h44 : σ 4 = 4 := by decide
  have heps10 : ∀ m : Fin 5, eps5 ![m, i, j, 1, 0] = -eps5 ![m, i, j, 0, 1] := fun m => by
    rw [eps5_swap_34]
  have hterm01 :
      (-(∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, σ 0, σ 1] : A))) •
        (ExteriorAlgebra.ι A (ω (σ 0)) * ExteriorAlgebra.ι A (ω (σ 1))) =
      -((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, i, j, 0, 1] : A)) •
        (ExteriorAlgebra.ι A (ω 0) * ExteriorAlgebra.ι A (ω 1))) := by
    rw [h01, h10, hanti (ω 1) (ω 0), smul_neg, neg_smul, neg_neg]
    simp_rw [heps10, Int.cast_neg, mul_neg, Finset.sum_neg_distrib, neg_smul]
  rw [Fin.sum_univ_five, Fin.sum_univ_five]
  simp only [Fin.sum_univ_five, Fin.reduceLT, ↓reduceIte, add_zero, zero_add]
  simp only [Fin.sum_univ_five] at hterm01
  rw [hterm01, h01, h10, h22, h33, h44]
  simp only [neg_smul]
  abel

private lemma sum_eps5_zero {A : Type*} [CommRing A] (z : Fin 5 → A) {a b p q : Fin 5}
    (h : ∀ m : Fin 5, eps5Calc ![m, a, b, p, q] = 0) :
    ∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, p, q] : A) = 0 :=
  Finset.sum_eq_zero fun m _ => by rw [eps5_eq_eps5Calc, h m]; simp

private lemma sum_eps5_single {A : Type*} [CommRing A] (z : Fin 5 → A) {a b p q m₀ : Fin 5} {s : ℤ}
    (hs : eps5Calc ![m₀, a, b, p, q] = s)
    (h0 : ∀ m : Fin 5, m ≠ m₀ → eps5Calc ![m, a, b, p, q] = 0) :
    ∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, p, q] : A) = (wt5 m₀ : A) * z m₀ * (s : A) := by
  rw [Finset.sum_eq_single m₀]
  · rw [eps5_eq_eps5Calc, hs]
  · intro m _ hm; rw [eps5_eq_eps5Calc, h0 m hm]; simp
  · intro h; exact (h (Finset.mem_univ _)).elim

/-- Pure-ring coefficient identity behind `ThetaForm_eq_neg_det3_smul_mu` for all `a < b`. -/
private lemma ThetaForm_det3_coeff {A : Type*} [CommRing A]
    (z : Fin 5 → A) (hz0 : z 0 = 1)
    (dtQ dth dtq : A) (dQ dh dq : Fin 5 → A)
    (hdQ4 : dQ 4 = 0) (hdh4 : dh 4 = 0) (hdq4 : dq 4 = 1)
    (hQ_eul : dQ 0 = -(z 1 * dQ 1 + z 2 * dQ 2 + z 3 * dQ 3))
    (hh_eul : dh 0 = -(z 1 * dh 1 + z 2 * dh 2 + z 3 * dh 3))
    (hq_eul : dq 0 = -(z 1 * dq 1 + z 2 * dq 2 + z 3 * dq 3 + 2 * z 4))
    (a b : Fin 5) (hab : a < b) :
    let w14 : A := -(dtq * (dQ 2 * dh 3 - dQ 3 * dh 2)) + dq 2 * (dtQ * dh 3 - dth * dQ 3) -
      dq 3 * (dtQ * dh 2 - dth * dQ 2)
    let w24 : A := -(dtq * (dQ 3 * dh 1 - dQ 1 * dh 3)) - dq 1 * (dtQ * dh 3 - dth * dQ 3) +
      dq 3 * (dtQ * dh 1 - dth * dQ 1)
    let w34 : A := -(dtq * (dQ 1 * dh 2 - dQ 2 * dh 1)) + dq 1 * (dtQ * dh 2 - dth * dQ 2) -
      dq 2 * (dtQ * dh 1 - dth * dQ 1)
    (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 1, 2] : A)) * (-(dtQ * dh 3 - dth * dQ 3)) +
     (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 1, 3] : A)) * (dtQ * dh 2 - dth * dQ 2) +
     (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 1, 4] : A)) * w14 +
     (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 2, 3] : A)) * (-(dtQ * dh 1 - dth * dQ 1)) +
     (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 2, 4] : A)) * w24 +
     (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 3, 4] : A)) * w34 =
      -(dtQ * (dh a * dq b - dh b * dq a) - dQ a * (dth * dq b - dtq * dh b) +
        dQ b * (dth * dq a - dtq * dh a)) := by
  intro w14 w24 w34
  fin_cases a <;> fin_cases b <;> try (exfalso; revert hab; decide)
  · simp only [Fin.reduceFinMk]
    rw [sum_eps5_zero z (by decide), sum_eps5_zero z (by decide), sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 4) (s := 1) (by decide) (by decide),
      sum_eps5_single z (m₀ := 3) (s := -1) (by decide) (by decide),
      sum_eps5_single z (m₀ := 2) (s := 1) (by decide) (by decide),
      hQ_eul, hh_eul, hq_eul]
    dsimp only [wt5, w14, w24, w34]; push_cast; ring
  · simp only [Fin.reduceFinMk]
    rw [sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 4) (s := -1) (by decide) (by decide),
      sum_eps5_single z (m₀ := 3) (s := 1) (by decide) (by decide),
      sum_eps5_zero z (by decide), sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 1) (s := -1) (by decide) (by decide),
      hQ_eul, hh_eul, hq_eul]
    dsimp only [wt5, w14, w24, w34]; push_cast; ring
  · simp only [Fin.reduceFinMk]
    rw [sum_eps5_single z (m₀ := 4) (s := 1) (by decide) (by decide),
      sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 2) (s := -1) (by decide) (by decide),
      sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 1) (s := 1) (by decide) (by decide),
      sum_eps5_zero z (by decide),
      hQ_eul, hh_eul, hq_eul]
    dsimp only [wt5, w14, w24, w34]; push_cast; ring
  · simp only [Fin.reduceFinMk]
    rw [sum_eps5_single z (m₀ := 3) (s := -1) (by decide) (by decide),
      sum_eps5_single z (m₀ := 2) (s := 1) (by decide) (by decide),
      sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 1) (s := -1) (by decide) (by decide),
      sum_eps5_zero z (by decide), sum_eps5_zero z (by decide),
      hQ_eul, hh_eul, hq_eul, hdQ4, hdh4, hdq4]
    dsimp only [wt5, w14, w24, w34]; push_cast; ring
  · simp only [Fin.reduceFinMk]
    rw [sum_eps5_zero z (by decide), sum_eps5_zero z (by decide), sum_eps5_zero z (by decide),
      sum_eps5_zero z (by decide), sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 0) (s := 1) (by decide) (by decide), hz0]
    dsimp only [wt5, w14, w24, w34]; push_cast; ring
  · simp only [Fin.reduceFinMk]
    rw [sum_eps5_zero z (by decide), sum_eps5_zero z (by decide), sum_eps5_zero z (by decide),
      sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 0) (s := -1) (by decide) (by decide),
      sum_eps5_zero z (by decide), hz0]
    dsimp only [wt5, w14, w24, w34]; push_cast; ring
  · simp only [Fin.reduceFinMk]
    rw [sum_eps5_zero z (by decide), sum_eps5_zero z (by decide), sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 0) (s := 1) (by decide) (by decide),
      sum_eps5_zero z (by decide), sum_eps5_zero z (by decide), hz0, hdQ4, hdh4, hdq4]
    dsimp only [wt5, w14, w24, w34]; push_cast; ring
  · simp only [Fin.reduceFinMk]
    rw [sum_eps5_zero z (by decide), sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 0) (s := 1) (by decide) (by decide),
      sum_eps5_zero z (by decide), sum_eps5_zero z (by decide), sum_eps5_zero z (by decide), hz0]
    dsimp only [wt5, w14, w24, w34]; push_cast; ring
  · simp only [Fin.reduceFinMk]
    rw [sum_eps5_zero z (by decide),
      sum_eps5_single z (m₀ := 0) (s := -1) (by decide) (by decide),
      sum_eps5_zero z (by decide), sum_eps5_zero z (by decide), sum_eps5_zero z (by decide),
      sum_eps5_zero z (by decide), hz0, hdQ4, hdh4, hdq4]
    dsimp only [wt5, w14, w24, w34]; push_cast; ring
  · simp only [Fin.reduceFinMk]
    rw [sum_eps5_single z (m₀ := 0) (s := 1) (by decide) (by decide),
      sum_eps5_zero z (by decide), sum_eps5_zero z (by decide), sum_eps5_zero z (by decide),
      sum_eps5_zero z (by decide), sum_eps5_zero z (by decide), hz0, hdQ4, hdh4, hdq4]
    dsimp only [wt5, w14, w24, w34]; push_cast; ring

/-- **Pure-Ring 3×3 Determinant Formula for `ThetaForm` on a Smooth Complete Intersection:**
When `z 0 = 1`, `ω 0 = 0`, and `(Q₂, h, u + Q₁)` satisfy the differential & Euler relations with
smooth Jacobian unit combo `c₂₃ J₂₃ + c₃₁ J₃₁ + c₁₂ J₁₂ = 1`, every `ThetaForm z ω i j` equals
`-det([[dtQ, dQ i, dQ j], [dth, dh i, dh j], [dtq, dq i, dq j]]) • μ`! -/
theorem ThetaForm_eq_neg_det3_smul_mu {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (hz0 : z 0 = 1) (hω0 : ω 0 = 0)
    (dtQ dth dtq : A) (dQ dh dq : Fin 5 → A)
    (hdQ4 : dQ 4 = 0) (hdh4 : dh 4 = 0) (hdq4 : dq 4 = 1)
    (hQ_rel : dtQ • dt + dQ 1 • ω 1 + dQ 2 • ω 2 + dQ 3 • ω 3 = 0)
    (hh_rel : dth • dt + dh 1 • ω 1 + dh 2 • ω 2 + dh 3 • ω 3 = 0)
    (hq_rel : ω 4 = -(dtq • dt + dq 1 • ω 1 + dq 2 • ω 2 + dq 3 • ω 3))
    (hQ_eul : dQ 0 = -(z 1 * dQ 1 + z 2 * dQ 2 + z 3 * dQ 3))
    (hh_eul : dh 0 = -(z 1 * dh 1 + z 2 * dh 2 + z 3 * dh 3))
    (hq_eul : dq 0 = -(z 1 * dq 1 + z 2 * dq 2 + z 3 * dq 3 + 2 * z 4))
    (c₂₃ c₃₁ c₁₂ : A)
    (hunit : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₁ * (dQ 3 * dh 1 - dQ 1 * dh 3) +
      c₁₂ * (dQ 1 * dh 2 - dQ 2 * dh 1) = 1)
    (i j : Fin 5) :
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι (ω 1))) - c₃₁ • (ι dt * ι (ω 2)) - c₁₂ • (ι dt * ι (ω 3))
    (ThetaForm z ω i j).1 =
      -((dtQ * (dh i * dq j - dh j * dq i) - dQ i * (dth * dq j - dtq * dh j) +
        dQ j * (dth * dq i - dtq * dh i)) • μ) := by
  intro ι μ
  obtain ⟨hdt1, hdt2, hdt3, h23, h31, h12⟩ :=
    wedge2_eq_mu_of_unit_jac dt (ω 1) (ω 2) (ω 3) dtQ (dQ 1) (dQ 2) (dQ 3)
      dth (dh 1) (dh 2) (dh 3) c₂₃ c₃₁ c₁₂ hQ_rel hh_rel hunit
  change ι dt * ι (ω 1) = -((dQ 2 * dh 3 - dQ 3 * dh 2) • μ) at hdt1
  change ι dt * ι (ω 2) = -((dQ 3 * dh 1 - dQ 1 * dh 3) • μ) at hdt2
  change ι dt * ι (ω 3) = -((dQ 1 * dh 2 - dQ 2 * dh 1) • μ) at hdt3
  change ι (ω 2) * ι (ω 3) = -((dtQ * dh 1 - dth * dQ 1) • μ) at h23
  change ι (ω 3) * ι (ω 1) = -((dtQ * dh 2 - dth * dQ 2) • μ) at h31
  change ι (ω 1) * ι (ω 2) = -((dtQ * dh 3 - dth * dQ 3) • μ) at h12
  have hsq : ∀ v : KaehlerDifferential K A, ι v * ι v = 0 := fun v => ExteriorAlgebra.ι_sq_zero v
  have hanti : ∀ u v : KaehlerDifferential K A, ι u * ι v = -(ι v * ι u) := fun u v => by
    have h := ExteriorAlgebra.ι_sq_zero (R := A) (u + v)
    rw [map_add, add_mul, mul_add, mul_add, ExteriorAlgebra.ι_sq_zero, ExteriorAlgebra.ι_sq_zero,
      zero_add, add_zero] at h
    exact eq_neg_of_add_eq_zero_left h
  have h13 : ι (ω 1) * ι (ω 3) = (dtQ * dh 2 - dth * dQ 2) • μ := by
    rw [hanti (ω 1) (ω 3), h31, neg_neg]
  have h21 : ι (ω 2) * ι (ω 1) = (dtQ * dh 3 - dth * dQ 3) • μ := by
    rw [hanti (ω 2) (ω 1), h12, neg_neg]
  have h32 : ι (ω 3) * ι (ω 2) = (dtQ * dh 1 - dth * dQ 1) • μ := by
    rw [hanti (ω 3) (ω 2), h23, neg_neg]
  let w14 : A := -(dtq * (dQ 2 * dh 3 - dQ 3 * dh 2)) + dq 2 * (dtQ * dh 3 - dth * dQ 3) -
    dq 3 * (dtQ * dh 2 - dth * dQ 2)
  let w24 : A := -(dtq * (dQ 3 * dh 1 - dQ 1 * dh 3)) - dq 1 * (dtQ * dh 3 - dth * dQ 3) +
    dq 3 * (dtQ * dh 1 - dth * dQ 1)
  let w34 : A := -(dtq * (dQ 1 * dh 2 - dQ 2 * dh 1)) + dq 1 * (dtQ * dh 2 - dth * dQ 2) -
    dq 2 * (dtQ * dh 1 - dth * dQ 1)
  have h14 : ι (ω 1) * ι (ω 4) = w14 • μ := by
    rw [hq_rel, map_neg, mul_neg, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      mul_add, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, Algebra.mul_smul_comm, hsq (ω 1), smul_zero, add_zero,
      hanti (ω 1) dt, hdt1, h12, h13]
    simp only [neg_neg, smul_smul, neg_add, ← neg_smul, ← add_smul, w14]
    congr 1; ring
  have h24 : ι (ω 2) * ι (ω 4) = w24 • μ := by
    rw [hq_rel, map_neg, mul_neg, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      mul_add, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, Algebra.mul_smul_comm, hsq (ω 2), smul_zero, add_zero,
      hanti (ω 2) dt, hdt2, h21, h23]
    simp only [neg_neg, smul_smul, neg_add, ← neg_smul, ← add_smul, w24]
    congr 1; ring
  have h34 : ι (ω 3) * ι (ω 4) = w34 • μ := by
    rw [hq_rel, map_neg, mul_neg, map_add, map_add, map_add, map_smul, map_smul, map_smul, map_smul,
      mul_add, mul_add, mul_add, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      Algebra.mul_smul_comm, Algebra.mul_smul_comm, hsq (ω 3), smul_zero, add_zero,
      hanti (ω 3) dt, hdt3, h31, h32]
    simp only [neg_neg, smul_smul, neg_add, ← neg_smul, ← add_smul, w34]
    congr 1; ring
  -- Helper: expand `(ThetaForm z ω a b).1` cleanly as `(coeff) • μ`:
  have hExp : ∀ a b : Fin 5,
      (ThetaForm z ω a b).1 =
        ((∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 1, 2] : A)) * (-(dtQ * dh 3 - dth * dQ 3)) +
         (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 1, 3] : A)) * (dtQ * dh 2 - dth * dQ 2) +
         (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 1, 4] : A)) * w14 +
         (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 2, 3] : A)) * (-(dtQ * dh 1 - dth * dQ 1)) +
         (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 2, 4] : A)) * w24 +
         (∑ m : Fin 5, (wt5 m : A) * z m * (eps5 ![m, a, b, 3, 4] : A)) * w34) • μ := by
    intro a b
    rw [ThetaForm, sumPairs_val]
    simp only [Fin.sum_univ_five, Fin.reduceLT, ↓reduceIte, add_zero, zero_add,
      hω0, map_zero, zero_mul, smul_zero]
    change _ • (ι (ω 1) * ι (ω 2)) + _ • (ι (ω 1) * ι (ω 3)) + _ • (ι (ω 1) * ι (ω 4)) +
        (_ • (ι (ω 2) * ι (ω 3)) + _ • (ι (ω 2) * ι (ω 4))) + _ • (ι (ω 3) * ι (ω 4)) = _
    rw [h12, h13, h14, h23, h24, h34]
    simp only [smul_smul, ← neg_smul, ← add_smul]
    congr 1; ring
  have hCase : ∀ a b : Fin 5, a < b →
      (ThetaForm z ω a b).1 =
        -((dtQ * (dh a * dq b - dh b * dq a) - dQ a * (dth * dq b - dtq * dh b) +
          dQ b * (dth * dq a - dtq * dh a)) • μ) := by
    intro a b hab
    rw [hExp a b, ← neg_smul]
    congr 1
    exact ThetaForm_det3_coeff z hz0 dtQ dth dtq dQ dh dq hdQ4 hdh4 hdq4 hQ_eul hh_eul hq_eul a b hab
  rcases lt_trichotomy i j with hij | rfl | hji
  · exact hCase i j hij
  · rw [ThetaForm_self, Submodule.coe_zero]
    have h0 : dtQ * (dh i * dq i - dh i * dq i) - dQ i * (dth * dq i - dtq * dh i) +
        dQ i * (dth * dq i - dtq * dh i) = 0 := by ring
    rw [h0, zero_smul, neg_zero]
  · rw [ThetaForm_anticomm, Submodule.coe_neg, hCase j i hji, neg_neg, ← neg_smul]
    congr 1; ring

/-- **Pure-Ring Coboundary Identity for `omegaSec` on Chart 0:**
With `a2 * c3 + a3 * c1 = 1`, `G_k = c1 * dQ k + c2 * dh k + c3 * dq k`, `c1 * dtQ + c2 * dth + c3 * dtq = 0`,
and `Ginv_k * G_k = 1`, `-(R0 * Ginv_i * Ginv_j) • ThetaForm_ij = b0(j) - b0(i)` where
`b0(k) = -(R0 * Ginv_k * (a2 * (dtQ * dh k - dth * dQ k) + a3 * (dth * dq k - dtq * dh k))) • μ`! -/
theorem thetaForm_coboundary_chart0 {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (hz0 : z 0 = 1) (hω0 : ω 0 = 0)
    (dtQ dth dtq : A) (dQ dh dq : Fin 5 → A)
    (hdQ4 : dQ 4 = 0) (hdh4 : dh 4 = 0) (hdq4 : dq 4 = 1)
    (hQ_rel : dtQ • dt + dQ 1 • ω 1 + dQ 2 • ω 2 + dQ 3 • ω 3 = 0)
    (hh_rel : dth • dt + dh 1 • ω 1 + dh 2 • ω 2 + dh 3 • ω 3 = 0)
    (hq_rel : ω 4 = -(dtq • dt + dq 1 • ω 1 + dq 2 • ω 2 + dq 3 • ω 3))
    (hQ_eul : dQ 0 = -(z 1 * dQ 1 + z 2 * dQ 2 + z 3 * dQ 3))
    (hh_eul : dh 0 = -(z 1 * dh 1 + z 2 * dh 2 + z 3 * dh 3))
    (hq_eul : dq 0 = -(z 1 * dq 1 + z 2 * dq 2 + z 3 * dq 3 + 2 * z 4))
    (c₂₃ c₃₁ c₁₂ : A)
    (hunit : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₁ * (dQ 3 * dh 1 - dQ 1 * dh 3) +
      c₁₂ * (dQ 1 * dh 2 - dQ 2 * dh 1) = 1)
    (c1 c2 c3 a2 a3 R0 : A)
    (ha : a2 * c3 + a3 * c1 = 1) (hdtH : c1 * dtQ + c2 * dth + c3 * dtq = 0)
    (i j : Fin 5) (Gi Gj Ginvi Ginvj : A)
    (hGi : Gi = c1 * dQ i + c2 * dh i + c3 * dq i)
    (hGj : Gj = c1 * dQ j + c2 * dh j + c3 * dq j)
    (hinv_i : Ginvi * Gi = 1) (hinv_j : Ginvj * Gj = 1) :
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι (ω 1))) - c₃₁ • (ι dt * ι (ω 2)) - c₁₂ • (ι dt * ι (ω 3))
    let B : Fin 5 → A := fun k =>
      a2 * (dtQ * dh k - dth * dQ k) + a3 * (dth * dq k - dtq * dh k)
    (-(R0 * Ginvi * Ginvj)) • (ThetaForm z ω i j).1 =
      (-(R0 * Ginvj * B j)) • μ - (-(R0 * Ginvi * B i)) • μ := by
  intro ι μ B
  rw [ThetaForm_eq_neg_det3_smul_mu dt z ω hz0 hω0 dtQ dth dtq dQ dh dq hdQ4 hdh4 hdq4
    hQ_rel hh_rel hq_rel hQ_eul hh_eul hq_eul c₂₃ c₃₁ c₁₂ hunit i j,
    smul_neg, smul_smul, ← neg_smul, ← sub_smul]
  congr 1
  dsimp only [B]
  linear_combination
    -(R0 * Ginvi * Ginvj * (dtQ * (dh i * dq j - dh j * dq i) - dQ i * (dth * dq j - dtq * dh j) +
      dQ j * (dth * dq i - dtq * dh i))) * ha
    + (R0 * Ginvi * Ginvj * (a2 * (dQ i * dh j - dQ j * dh i) + a3 * (dh i * dq j - dh j * dq i))) * hdtH
    + (R0 * Ginvi * Ginvj * (a2 * (dtQ * dh j - dth * dQ j) + a3 * (dth * dq j - dtq * dh j))) * hGi
    - (R0 * Ginvi * Ginvj * (a2 * (dtQ * dh i - dth * dQ i) + a3 * (dth * dq i - dtq * dh i))) * hGj
    - (R0 * Ginvj * (a2 * (dtQ * dh j - dth * dQ j) + a3 * (dth * dq j - dtq * dh j))) * hinv_i
    + (R0 * Ginvi * (a2 * (dtQ * dh i - dth * dQ i) + a3 * (dth * dq i - dtq * dh i))) * hinv_j

/-- **Pure-Ring Coboundary Identity for `omegaSec` on Chart 1 (`z 1 = 1, ω 1 = 0`):**
Immediate corollary of `thetaForm_coboundary_chart0` + `ThetaForm_swap01`! -/
theorem thetaForm_coboundary_chart1 {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (z : Fin 5 → A) (ω : Fin 5 → KaehlerDifferential K A)
    (hz1 : z 1 = 1) (hω1 : ω 1 = 0)
    (dtQ dth dtq : A) (dQ dh dq : Fin 5 → A)
    (hdQ4 : dQ 4 = 0) (hdh4 : dh 4 = 0) (hdq4 : dq 4 = 1)
    (hQ_rel : dtQ • dt + dQ 0 • ω 0 + dQ 2 • ω 2 + dQ 3 • ω 3 = 0)
    (hh_rel : dth • dt + dh 0 • ω 0 + dh 2 • ω 2 + dh 3 • ω 3 = 0)
    (hq_rel : ω 4 = -(dtq • dt + dq 0 • ω 0 + dq 2 • ω 2 + dq 3 • ω 3))
    (hQ_eul : dQ 1 = -(z 0 * dQ 0 + z 2 * dQ 2 + z 3 * dQ 3))
    (hh_eul : dh 1 = -(z 0 * dh 0 + z 2 * dh 2 + z 3 * dh 3))
    (hq_eul : dq 1 = -(z 0 * dq 0 + z 2 * dq 2 + z 3 * dq 3 + 2 * z 4))
    (c₂₃ c₃₀ c₀₂ : A)
    (hunit : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₀ * (dQ 3 * dh 0 - dQ 0 * dh 3) +
      c₀₂ * (dQ 0 * dh 2 - dQ 2 * dh 0) = 1)
    (c1 c2 c3 a2 a3 R1 : A)
    (ha : a2 * c3 + a3 * c1 = 1) (hdtH : c1 * dtQ + c2 * dth + c3 * dtq = 0)
    (i j : Fin 5) (Gi Gj Ginvi Ginvj : A)
    (hGi : Gi = c1 * dQ i + c2 * dh i + c3 * dq i)
    (hGj : Gj = c1 * dQ j + c2 * dh j + c3 * dq j)
    (hinv_i : Ginvi * Gi = 1) (hinv_j : Ginvj * Gj = 1) :
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ₁ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι (ω 0))) - c₃₀ • (ι dt * ι (ω 2)) - c₀₂ • (ι dt * ι (ω 3))
    let B : Fin 5 → A := fun k =>
      a2 * (dtQ * dh k - dth * dQ k) + a3 * (dth * dq k - dtq * dh k)
    (-(R1 * Ginvi * Ginvj)) • (ThetaForm z ω i j).1 =
      (R1 * Ginvj * B j) • μ₁ - (R1 * Ginvi * B i) • μ₁ := by
  intro ι μ₁ B
  let σ := Equiv.swap (0 : Fin 5) 1
  have hσ0 : σ 0 = 1 := by decide
  have hσ1 : σ 1 = 0 := by decide
  have hσ2 : σ 2 = 2 := by decide
  have hσ3 : σ 3 = 3 := by decide
  have hσ4 : σ 4 = 4 := by decide
  have hswap := ThetaForm_swap01 z ω i j
  have hTh : (ThetaForm z ω i j).1 = -(ThetaForm (z ∘ σ) (ω ∘ σ) (σ i) (σ j)).1 := by
    have h1 := congrArg (fun x => -x.1) hswap
    simpa [Submodule.coe_neg] using h1.symm
  rw [hTh, smul_neg]
  have hc0 := thetaForm_coboundary_chart0 dt (z ∘ σ) (ω ∘ σ)
    (by simp only [Function.comp_apply, hσ0]; exact hz1)
    (by simp only [Function.comp_apply, hσ0]; exact hω1)
    dtQ dth dtq (dQ ∘ σ) (dh ∘ σ) (dq ∘ σ)
    (by simp only [Function.comp_apply, hσ4]; exact hdQ4)
    (by simp only [Function.comp_apply, hσ4]; exact hdh4)
    (by simp only [Function.comp_apply, hσ4]; exact hdq4)
    (by simp only [Function.comp_apply, hσ1, hσ2, hσ3]; exact hQ_rel)
    (by simp only [Function.comp_apply, hσ1, hσ2, hσ3]; exact hh_rel)
    (by simp only [Function.comp_apply, hσ1, hσ2, hσ3, hσ4]; exact hq_rel)
    (by simp only [Function.comp_apply, hσ0, hσ1, hσ2, hσ3]; exact hQ_eul)
    (by simp only [Function.comp_apply, hσ0, hσ1, hσ2, hσ3]; exact hh_eul)
    (by simp only [Function.comp_apply, hσ0, hσ1, hσ2, hσ3, hσ4]; exact hq_eul)
    c₂₃ c₃₀ c₀₂
    (by simp only [Function.comp_apply, hσ1, hσ2, hσ3]; exact hunit)
    c1 c2 c3 a2 a3 R1 ha hdtH (σ i) (σ j) Gi Gj Ginvi Ginvj
    (by simp only [Function.comp_apply, Equiv.swap_apply_self, σ]; exact hGi)
    (by simp only [Function.comp_apply, Equiv.swap_apply_self, σ]; exact hGj)
    hinv_i hinv_j
  simp only [Function.comp_apply, hσ1, hσ2, hσ3, Equiv.swap_apply_self, σ] at hc0
  change -(-(R1 * Ginvi * Ginvj) • (ThetaForm (z ∘ σ) (ω ∘ σ) (σ i) (σ j)).1) = _
  rw [hc0]
  dsimp only [μ₁, B, ι]
  simp only [neg_smul]
  abel

/-- **5-Line Pure-Ring Chart-Overlap Generator Identity (`mu1_eq_neg_T_smul_mu0`):**
On any commutative `K`-algebra `A` where `T * S = 1`, `μ₁ = -(T • μ₀)` (zero torsion-freeness needed!). -/
theorem mu1_eq_neg_T_smul_mu0 {K A : Type u} [CommRing K] [CommRing A] [Algebra K A]
    (dt : KaehlerDifferential K A) (T S u₂ u₃ : A) (hTS : T * S = 1)
    (ω₁ ω₂ ω₃ : KaehlerDifferential K A)
    (dtQ dth : A) (dQ dh : Fin 4 → A)
    (hQ_rel : dtQ • dt + dQ 1 • ω₁ + dQ 2 • ω₂ + dQ 3 • ω₃ = 0)
    (hh_rel : dth • dt + dh 1 • ω₁ + dh 2 • ω₂ + dh 3 • ω₃ = 0)
    (hQ_eul : dQ 0 = -(T * dQ 1 + u₂ * dQ 2 + u₃ * dQ 3))
    (hh_eul : dh 0 = -(T * dh 1 + u₂ * dh 2 + u₃ * dh 3))
    (c₂₃ c₃₁ c₁₂ c'₂₃ c'₃₀ c'₀₂ : A)
    (hunit0 : c₂₃ * (dQ 2 * dh 3 - dQ 3 * dh 2) + c₃₁ * (dQ 3 * dh 1 - dQ 1 * dh 3) +
      c₁₂ * (dQ 1 * dh 2 - dQ 2 * dh 1) = 1)
    (hunit1 : c'₂₃ * ((S * dQ 2) * (S ^ 2 * dh 3) - (S * dQ 3) * (S ^ 2 * dh 2)) +
      c'₃₀ * ((S * dQ 3) * (S ^ 2 * dh 0) - (S * dQ 0) * (S ^ 2 * dh 3)) +
      c'₀₂ * ((S * dQ 0) * (S ^ 2 * dh 2) - (S * dQ 2) * (S ^ 2 * dh 0)) = 1)
    (ω'₀ ω'₂ ω'₃ : KaehlerDifferential K A)
    (hω'0 : ω'₀ = (-(S ^ 2)) • ω₁)
    (hω'2 : ω'₂ = S • ω₂ - (S ^ 2 * u₂) • ω₁)
    (hω'3 : ω'₃ = S • ω₃ - (S ^ 2 * u₃) • ω₁) :
    let ι := ExteriorAlgebra.ι A (M := KaehlerDifferential K A)
    let μ₀ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c₂₃ • (ι dt * ι ω₁)) - c₃₁ • (ι dt * ι ω₂) - c₁₂ • (ι dt * ι ω₃)
    let μ₁ : ExteriorAlgebra A (KaehlerDifferential K A) :=
      -(c'₂₃ • (ι dt * ι ω'₀)) - c'₃₀ • (ι dt * ι ω'₂) - c'₀₂ • (ι dt * ι ω'₃)
    μ₁ = -(T • μ₀) := by
  intro ι μ₀ μ₁
  obtain ⟨hdt1, hdt2, hdt3, _, _, _⟩ :=
    wedge2_eq_mu_of_unit_jac dt ω₁ ω₂ ω₃ dtQ (dQ 1) (dQ 2) (dQ 3)
      dth (dh 1) (dh 2) (dh 3) c₂₃ c₃₁ c₁₂ hQ_rel hh_rel hunit0
  change ι dt * ι ω₁ = -((dQ 2 * dh 3 - dQ 3 * dh 2) • μ₀) at hdt1
  change ι dt * ι ω₂ = -((dQ 3 * dh 1 - dQ 1 * dh 3) • μ₀) at hdt2
  change ι dt * ι ω₃ = -((dQ 1 * dh 2 - dQ 2 * dh 1) • μ₀) at hdt3
  have hp0 : ι dt * ι ω'₀ = (T * ((S * dQ 2) * (S ^ 2 * dh 3) - (S * dQ 3) * (S ^ 2 * dh 2))) • μ₀ := by
    rw [hω'0, map_smul, Algebra.mul_smul_comm, hdt1, smul_neg, smul_smul, ← neg_smul]
    congr 1
    linear_combination -(S ^ 2 * (dQ 2 * dh 3 - dQ 3 * dh 2)) * hTS
  have hp2 : ι dt * ι ω'₂ = (T * ((S * dQ 3) * (S ^ 2 * dh 0) - (S * dQ 0) * (S ^ 2 * dh 3))) • μ₀ := by
    rw [hω'2, map_sub, map_smul, map_smul, mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      hdt2, hdt1, smul_neg, smul_neg, smul_smul, smul_smul, sub_neg_eq_add, ← neg_smul, ← add_smul]
    congr 1
    rw [hQ_eul, hh_eul]
    linear_combination
      (S * (dQ 3 * dh 1 - dQ 1 * dh 3) * (T * S + 1) - S ^ 2 * u₂ * (dQ 2 * dh 3 - dQ 3 * dh 2)) * hTS
  have hp3 : ι dt * ι ω'₃ = (T * ((S * dQ 0) * (S ^ 2 * dh 2) - (S * dQ 2) * (S ^ 2 * dh 0))) • μ₀ := by
    rw [hω'3, map_sub, map_smul, map_smul, mul_sub, Algebra.mul_smul_comm, Algebra.mul_smul_comm,
      hdt3, hdt1, smul_neg, smul_neg, smul_smul, smul_smul, sub_neg_eq_add, ← neg_smul, ← add_smul]
    congr 1
    rw [hQ_eul, hh_eul]
    linear_combination
      (S * (dQ 1 * dh 2 - dQ 2 * dh 1) * (T * S + 1) - S ^ 2 * u₃ * (dQ 2 * dh 3 - dQ 3 * dh 2)) * hTS
  dsimp only [μ₁]
  rw [hp0, hp2, hp3]
  simp only [smul_smul, sub_eq_add_neg, ← neg_smul, ← add_smul]
  congr 1
  linear_combination -T * hunit1

/-- **Pure-Ring Overlap Difference `b₀(i) - b₁(i) = +S³⁷ (A₀₂ A₁₃ - A₀₃ A₁₂) R₀ (∂_t h) • μ₀`:**
Independent of the open index `i : Fin 5`! -/
theorem overlap_b0_sub_b1_eq {A M : Type u} [CommRing A] [AddCommGroup M] [Module A M]
    (T S : A) (hTS : T * S = 1)
    (c1 c2 c3 A02 A03 A12 A13 R0 dtQ dth dtq dQi dhi dqi Gi Ginvi : A)
    (h0 : A02 * c3 + A03 * c1 = 1)
    (h1 : A12 * c3 + A13 * c1 = T ^ 37)
    (hdtH : c1 * dtQ + c2 * dth + c3 * dtq = 0)
    (hGi : Gi = c1 * dQi + c2 * dhi + c3 * dqi)
    (hinv : Ginvi * Gi = 1)
    (μ₀ μ₁ : M) (hμ : μ₁ = -(T • μ₀))
    (i : Fin 5) (R1 Ginv1i B1i : A)
    (hR1 : R1 = S ^ 6 * R0)
    (hGinv1 : Ginv1i = T ^ (6 - wt5 i) * Ginvi)
    (hB1 : B1i = S ^ (38 - wt5 i) * (A12 * (dtQ * dhi - dth * dQi) + A13 * (dth * dqi - dtq * dhi))) :
    (-(R0 * Ginvi * (A02 * (dtQ * dhi - dth * dQi) + A03 * (dth * dqi - dtq * dhi)))) • μ₀ -
      (R1 * Ginv1i * B1i) • μ₁ =
    (S ^ 37 * (A02 * A13 - A03 * A12) * R0 * dth) • μ₀ := by
  rw [hμ, smul_neg, sub_neg_eq_add, smul_smul, ← add_smul]
  congr 1
  have hwi := wt5_le_two i
  have hexp_ST : S ^ 6 * T ^ (6 - wt5 i) * S ^ (38 - wt5 i) * T = S ^ 37 := by
    have hpowTS : (T * S) ^ (6 - wt5 i) = 1 := by rw [hTS, one_pow]
    have hpowTS' : T * S = 1 := hTS
    have hsplit : 38 - wt5 i = (6 - wt5 i) + 32 := by omega
    rw [hsplit, pow_add]
    calc S ^ 6 * T ^ (6 - wt5 i) * (S ^ (6 - wt5 i) * S ^ 32) * T
        = (T * S) ^ (6 - wt5 i) * (T * S) * S ^ 37 := by rw [mul_pow]; ring
      _ = S ^ 37 := by rw [hpowTS, hpowTS', one_mul, one_mul]
  have hST37 : S ^ 37 * T ^ 37 = 1 := by rw [← mul_pow, mul_comm S T, hTS, one_pow]
  have h1' : (S ^ 37 * A12) * c3 + (S ^ 37 * A13) * c1 = 1 := by
    linear_combination S ^ 37 * h1 + hST37
  rw [hR1, hGinv1, hB1]
  have hterm : (S ^ 6 * R0) * (T ^ (6 - wt5 i) * Ginvi) *
      (S ^ (38 - wt5 i) * (A12 * (dtQ * dhi - dth * dQi) + A13 * (dth * dqi - dtq * dhi))) * T =
      R0 * Ginvi * ((S ^ 37 * A12) * (dtQ * dhi - dth * dQi) + (S ^ 37 * A13) * (dth * dqi - dtq * dhi)) := by
    linear_combination (R0 * Ginvi * (A12 * (dtQ * dhi - dth * dQi) + A13 * (dth * dqi - dtq * dhi))) * hexp_ST
  rw [hterm]
  set a2 := S ^ 37 * A12
  set a3 := S ^ 37 * A13
  have hd2 : A02 - a2 = (A02 * a3 - A03 * a2) * c1 := by linear_combination a2 * h0 - A02 * h1'
  have hd3 : A03 - a3 = -(A02 * a3 - A03 * a2) * c3 := by linear_combination a3 * h0 - A03 * h1'
  have hD : A02 * a3 - A03 * a2 = S ^ 37 * (A02 * A13 - A03 * A12) := by dsimp only [a2, a3]; ring
  rw [← hD]
  linear_combination
    -(R0 * Ginvi * (dtQ * dhi - dth * dQi)) * hd2
    - (R0 * Ginvi * (dth * dqi - dtq * dhi)) * hd3
    - (R0 * Ginvi * (A02 * a3 - A03 * a2) * dhi) * hdtH
    - (R0 * Ginvi * (A02 * a3 - A03 * a2) * dth) * hGi
    + ((A02 * a3 - A03 * a2) * R0 * dth) * hinv

private theorem thetaCoboundaryBundle_proof : ThetaCoboundaryBundle.{u} where
  ThetaForm_swap01 := @ThetaForm_swap01.{u}
  ThetaForm_eq_neg_det3_smul_mu := @ThetaForm_eq_neg_det3_smul_mu.{u}
  thetaForm_coboundary_chart0 := @thetaForm_coboundary_chart0.{u}
  thetaForm_coboundary_chart1 := @thetaForm_coboundary_chart1.{u}
  mu1_eq_neg_T_smul_mu0 := @mu1_eq_neg_T_smul_mu0.{u}
  overlap_b0_sub_b1_eq := @overlap_b0_sub_b1_eq.{u}

end ThetaCoboundaryProof

end FptGlobalOneForm

theorem solution : FptGlobalOneForm.ThetaCoboundaryBundle.{u} :=
  FptGlobalOneForm.thetaCoboundaryBundle_proof.{u}
