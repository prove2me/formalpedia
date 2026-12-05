-- Prove2me | Definitions.hex_0d.hex_94.Def_WeilConjectures_P1Proper_ThickenStep
-- name    : WeilConjectures_P1Proper_ThickenStep
-- status  : Definition
-- author  : @Idealson
-- created : 2026-11-30T14:39:52.068331+00:00
-- url     : https://prove2.me/theorems/0d943ce7-4c96-5600-99ee-08839d04e556
-- title:
--   Lifting finite étale covers along a nilpotent thickening of a proper scheme
-- statement:
--   Let $J$ be a nilpotent ideal of a ring $C$, $s:X\to\operatorname{Spec}C$ proper and $i:Z\to X$ the base change of $\operatorname{Spec}(C/J)$. Every finite étale $q_0:Y_0\to Z$ lifts to a finite étale $q:Y\to X$ with $Y_0=Y\times_XZ$ (cartesian square). For an ideal $I$ of $R$, `quotQuotIso` and `specQuotQuotIso` identify $(R/I^{n+2})/(I^{n+1})$ with $R/I^{n+1}$, the ideal $I^{n+1}$ being nilpotent in $R/I^{n+2}$.
-- source:
--   Auxiliary material of this formalization (algebraic geometry), with no single counterpart in the literature. Uses public platform statements on nilpotent thickenings. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_27.hex_a4.Def_WeilConjectures_P1Proper_NilpotentThickening
import Theorems.hex_e8.hex_cc.Thm_AlgebraicGeometry_exists_etale_isPullback_forall_existsUnique_comp_eq_of_isNilpotent

/-
Copyright (c) 2026 The Weil Conjectures formalization contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

/-! # Lifting finite étale covers along a nilpotent thickening of a proper scheme -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace WeilConjectures.P1Proper

set_option backward.isDefEq.respectTransparency.types false
set_option linter.unusedSectionVars false

theorem exists_isFinite_etale_isPullback_of_isNilpotent {C : Type} [CommRing C] {J : Ideal C}
    (hJ : IsNilpotent J) {X Z Y₀ : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of C)) [IsProper s]
    (i : Z ⟶ X) (s₀ : Z ⟶ Spec (CommRingCat.of (C ⧸ J)))
    (hi : IsPullback i s₀ s (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))))
    (q₀ : Y₀ ⟶ Z) [IsFinite q₀] [Etale q₀] :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ X) (_ : IsFinite q) (_ : Etale q) (j : Y₀ ⟶ Y),
      IsPullback j q₀ q i := by
  let φ := hi.isoPullback
  have hφ : φ.hom ≫ pullback.fst _ _ = i := hi.isoPullback_hom_fst
  obtain ⟨Y, q, hq, j, hj, -⟩ :=
    exists_etale_isPullback_forall_existsUnique_comp_eq_of_isNilpotent C J hJ s (q₀ ≫ φ.hom)
  have hj' : IsPullback j q₀ q i :=
    hj.of_iso (Iso.refl _) (Iso.refl _) φ.symm (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [← hφ])
  exact ⟨Y, q, isFinite_of_isPullback_of_isNilpotent hJ s i s₀ hi q q₀ j hj', hq, j, hj'⟩

theorem exists_isFinite_etale_isPullback_of_isNilpotent' {C : Type} [CommRing C] {J : Ideal C}
    (hJ : IsNilpotent J) {X Z Y₀ S₀ : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of C)) [IsProper s]
    (t : S₀ ⟶ Spec (CommRingCat.of C)) (e : S₀ ≅ Spec (CommRingCat.of (C ⧸ J)))
    (he : e.hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J)) = t)
    (i : Z ⟶ X) (s₀ : Z ⟶ S₀) (hi : IsPullback i s₀ s t)
    (q₀ : Y₀ ⟶ Z) [IsFinite q₀] [Etale q₀] :
    ∃ (Y : Scheme.{0}) (q : Y ⟶ X) (_ : IsFinite q) (_ : Etale q) (j : Y₀ ⟶ Y),
      IsPullback j q₀ q i := by
  have hi' : IsPullback i (s₀ ≫ e.hom) s
      (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk J))) :=
    hi.of_iso (Iso.refl _) (Iso.refl _) e (Iso.refl _) (by simp) (by simp) (by simp)
      (by simp [he])
  exact exists_isFinite_etale_isPullback_of_isNilpotent hJ s i _ hi' q₀

section Thickenings

variable {R : Type} [CommRing R] (I : Ideal R)

lemma isNilpotent_map_pow_succ (n : ℕ) :
    IsNilpotent ((I ^ (n + 1)).map (Ideal.Quotient.mk (I ^ (n + 1 + 1)))) := by
  refine ⟨2, ?_⟩
  rw [← Ideal.map_pow, ← pow_mul]
  change Ideal.map _ _ = ⊥
  rw [Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  exact Ideal.pow_le_pow_right (by omega)

/-- `(R ⧸ I^(n+2)) ⧸ I^(n+1) ≅ R ⧸ I^(n+1)`. -/
def quotQuotIso (n : ℕ) :
    CommRingCat.of ((R ⧸ I ^ (n + 1 + 1)) ⧸ (I ^ (n + 1)).map (Ideal.Quotient.mk (I ^ (n + 1 + 1))))
      ≅ CommRingCat.of (R ⧸ I ^ (n + 1)) :=
  (DoubleQuot.quotQuotEquivQuotOfLE (Ideal.pow_le_pow_right (I := I) (by omega :
    n + 1 ≤ n + 1 + 1))).toCommRingCatIso

/-- The isomorphism of spectra induced by `quotQuotIso`. -/
def specQuotQuotIso (n : ℕ) :
    Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ≅
      Spec (CommRingCat.of ((R ⧸ I ^ (n + 1 + 1)) ⧸
        (I ^ (n + 1)).map (Ideal.Quotient.mk (I ^ (n + 1 + 1))))) where
  hom := Spec.map (quotQuotIso I n).hom
  inv := Spec.map (quotQuotIso I n).inv
  hom_inv_id := by rw [← Spec.map_comp, Iso.inv_hom_id, Spec.map_id]
  inv_hom_id := by rw [← Spec.map_comp, Iso.hom_inv_id, Spec.map_id]

variable (sR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶ Spec (CommRingCat.of R))
  (hsR : ∀ n : ℕ, sR n = Spec.map (CommRingCat.ofHom (algebraMap R (R ⧸ I ^ (n + 1)))))
  (tR : ∀ n : ℕ, Spec (CommRingCat.of (R ⧸ I ^ (n + 1))) ⟶
    Spec (CommRingCat.of (R ⧸ I ^ (n + 1 + 1))))
  (htR : ∀ n : ℕ, tR n ≫ sR (n + 1) = sR n)

include hsR htR in

lemma specQuotQuotIso_hom_comp_eq_tR (n : ℕ) :
    (specQuotQuotIso I n).hom ≫ Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk
      ((I ^ (n + 1)).map (Ideal.Quotient.mk (I ^ (n + 1 + 1)))))) = tR n := by
  have : IsClosedImmersion (sR (n + 1)) := by
    rw [hsR]; exact IsClosedImmersion.spec_of_quotient_mk (R := CommRingCat.of R) _
  have : Mono (sR (n + 1)) := inferInstance
  rw [← cancel_mono (sR (n + 1)), htR, hsR, hsR]
  simp only [specQuotQuotIso, ← Spec.map_comp]
  congr 1

end Thickenings

end WeilConjectures.P1Proper


