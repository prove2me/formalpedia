-- Prove2me | Definitions.hex_50.hex_ed.Def_GroundTheory_HeightsAndTheta_Heights_EvalStalk
-- name    : GroundTheory_HeightsAndTheta_Heights_EvalStalk
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:34:51.60507+00:00
-- url     : https://prove2.me/theorems/50edcad8-eafc-4e52-93b4-7df9950ddee2
-- title:
--   Eval Stalk
-- statement:
--   Definitions and structural lemmas for Eval Stalk, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/EvalStalk.lean

import Mathlib
import Definitions.hex_89.hex_ad.Def_GroundTheory_HeightsAndTheta_Heights_ComplexPointsBase
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext
import Theorems.hex_31.hex_a8.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_add
import Theorems.hex_44.hex_64.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_mkSection
import Theorems.hex_91.hex_33.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_neg
import Theorems.hex_13.hex_f9.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_sub
import Theorems.hex_69.hex_95.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_val_zero
import Theorems.hex_7b.hex_29.Thm_P2M_GroundTheory_Heights__Heights_evalAt_conj_0a36b689fa81
import Theorems.hex_fe.hex_db.Thm_P2M_GroundTheory_Heights__Heights_evalAt_smul_010aa6ebac41
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_add
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_mkSection
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_neg
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_sub
attribute [local simp] GroundTheory.Arith.SchemeCoh.ProjTwist.val_zero


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.Heights₂.Heights
open AlgebraicGeometry CategoryTheory MvPolynomial GroundTheory.Arith.SchemeCoh
open scoped LinearAlgebra.Projectivization
universe u
attribute [local instance] MvPolynomial.gradedAlgebra
noncomputable section
variable {A : Type u} [CommRing A] {N : ℕ}
def IsOver (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (x : ProjectiveSpectrum (ProjSpace.grading A N)) :
    Prop :=
  ∀ d, ∀ f ∈ ProjSpace.grading A N d, f ∈ x.asHomogeneousIdeal ↔ evalAt ρ w f = 0
lemma IsOver.smul {ρ : A →+* ℂ} {w : Fin (N + 1) → ℂ} {x : ProjectiveSpectrum (ProjSpace.grading A N)}
    (h : IsOver ρ w x) {c : ℂ} (hc : c ≠ 0) : IsOver ρ (c • w) x := by
  intro d f hf
  rw [h d f hf, evalAt_smul ρ hf, mul_eq_zero, or_iff_right (pow_ne_zero _ hc)]
lemma IsOver.conj {ρ : A →+* ℂ} {w : Fin (N + 1) → ℂ} {x : ProjectiveSpectrum (ProjSpace.grading A N)}
    (h : IsOver ρ w x) : IsOver ((starRingEnd ℂ).comp ρ) (CP.conjVec w) x := by
  intro d f hf
  rw [h d f hf, evalAt_conj, map_eq_zero]
def evalLine (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) : MvPolynomial (Fin (N + 1)) A →+* Polynomial ℂ :=
  eval₂Hom (Polynomial.C.comp ρ) (fun k => Polynomial.C (w k) * Polynomial.X)
lemma evalLine_of_isHomogeneous (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ)
    {f : MvPolynomial (Fin (N + 1)) A} {d : ℕ} (hf : f.IsHomogeneous d) :
    evalLine ρ w f = Polynomial.C (evalAt ρ w f) * Polynomial.X ^ d := by
  rw [evalLine, coe_eval₂Hom, eval₂_eq', evalAt, eval₂_eq', map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hd : ∑ k, m k = d := by
    have := hf (mem_support_iff.mp hm)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using this
  simp only [RingHom.comp_apply, mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hd,
    map_mul, map_prod, map_pow]
  ring
lemma coeff_evalLine (ρ : A →+* ℂ) (w : Fin (N + 1) → ℂ) (f : MvPolynomial (Fin (N + 1)) A)
    (d : ℕ) : (evalLine ρ w f).coeff d = evalAt ρ w (homogeneousComponent d f) := by
  conv_lhs => rw [← sum_homogeneousComponent f]
  rw [map_sum, Polynomial.finsetSum_coeff]
  simp_rw [evalLine_of_isHomogeneous ρ w (homogeneousComponent_isHomogeneous _ _),
    Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Finset.mem_range, not_lt] at h
    rw [homogeneousComponent_eq_zero _ _ (Nat.lt_of_succ_le h)]
    simp
lemma evalLine_ne_zero {ρ : A →+* ℂ} {w : Fin (N + 1) → ℂ} {x : ProjectiveSpectrum (ProjSpace.grading A N)}
    (h : IsOver ρ w x) {f : MvPolynomial (Fin (N + 1)) A} (hf : f ∉ x.asHomogeneousIdeal) :
    evalLine ρ w f ≠ 0 := by
  intro h0
  apply hf
  rw [← sum_homogeneousComponent f]
  refine Ideal.sum_mem _ fun d _ => ?_
  refine (h d _ (homogeneousComponent_isHomogeneous d f)).2 ?_
  rw [← coeff_evalLine, h0, Polynomial.coeff_zero]
variable {ρ : A →+* ℂ} {w : Fin (N + 1) → ℂ} {x : ProjectiveSpectrum (ProjSpace.grading A N)}
def locToRatFunc (h : IsOver ρ w x) :
    Localization.AtPrime x.asHomogeneousIdeal.toIdeal →+* RatFunc ℂ :=
  IsLocalization.lift (M := x.asHomogeneousIdeal.toIdeal.primeCompl)
    (g := (algebraMap (Polynomial ℂ) (RatFunc ℂ)).comp (evalLine ρ w)) fun y => by
      rw [isUnit_iff_ne_zero, RingHom.comp_apply, ne_eq,
        map_eq_zero_iff _ (IsFractionRing.injective (Polynomial ℂ) (RatFunc ℂ))]
      exact evalLine_ne_zero h y.2
def atPrimeToRatFunc (h : IsOver ρ w x) :
    HomogeneousLocalization.AtPrime (ProjSpace.grading A N) x.asHomogeneousIdeal.toIdeal →+*
      RatFunc ℂ :=
  (locToRatFunc h).comp (algebraMap _ _)
lemma atPrimeToRatFunc_mk (h : IsOver ρ w x)
    (c : HomogeneousLocalization.NumDenSameDeg (ProjSpace.grading A N)
      x.asHomogeneousIdeal.toIdeal.primeCompl) :
    atPrimeToRatFunc h (HomogeneousLocalization.mk c) =
      algebraMap ℂ (RatFunc ℂ) (evalAt ρ w c.num / evalAt ρ w c.den) := by
  have hden : evalAt ρ w (c.den : MvPolynomial (Fin (N + 1)) A) ≠ 0 := fun h0 =>
    c.den_mem ((h _ _ c.den.2).2 h0)
  rw [atPrimeToRatFunc, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply,
    HomogeneousLocalization.val_mk, Localization.mk_eq_mk', locToRatFunc,
    IsLocalization.lift_mk'_spec]
  simp only [RingHom.comp_apply]
  rw [evalLine_of_isHomogeneous ρ w (c.num.2), evalLine_of_isHomogeneous ρ w (c.den.2),
    IsScalarTower.algebraMap_apply ℂ (Polynomial ℂ) (RatFunc ℂ), ← map_mul]
  congr 1
  rw [Polynomial.algebraMap_eq, mul_comm (Polynomial.C (evalAt ρ w c.den) * _), ← mul_assoc,
    ← Polynomial.C_mul, div_mul_cancel₀ _ hden]
lemma atPrimeToRatFunc_mem_range (h : IsOver ρ w x)
    (y : HomogeneousLocalization.AtPrime (ProjSpace.grading A N) x.asHomogeneousIdeal.toIdeal) :
    atPrimeToRatFunc h y ∈ (algebraMap ℂ (RatFunc ℂ)).range := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective y
  rw [atPrimeToRatFunc_mk]
  exact ⟨_, rfl⟩
def constEquiv : (algebraMap ℂ (RatFunc ℂ)).range ≃+* ℂ :=
  (RingEquiv.ofBijective (algebraMap ℂ (RatFunc ℂ)).rangeRestrict
    ⟨fun _ _ hab => (algebraMap ℂ (RatFunc ℂ)).injective (congrArg Subtype.val hab),
      RingHom.rangeRestrict_surjective _⟩).symm
def evalAtPrime (h : IsOver ρ w x) :
    HomogeneousLocalization.AtPrime (ProjSpace.grading A N) x.asHomogeneousIdeal.toIdeal →+* ℂ :=
  constEquiv.toRingHom.comp ((atPrimeToRatFunc h).codRestrict _ (atPrimeToRatFunc_mem_range h))
lemma algebraMap_evalAtPrime (h : IsOver ρ w x)
    (y : HomogeneousLocalization.AtPrime (ProjSpace.grading A N) x.asHomogeneousIdeal.toIdeal) :
    algebraMap ℂ (RatFunc ℂ) (evalAtPrime h y) = atPrimeToRatFunc h y := by
  obtain ⟨c, hc⟩ := atPrimeToRatFunc_mem_range h y
  have : evalAtPrime h y = c := by
    rw [evalAtPrime, RingHom.comp_apply, RingEquiv.toRingHom_eq_coe, RingEquiv.coe_toRingHom,
      constEquiv, RingEquiv.symm_apply_eq]
    exact Subtype.ext hc.symm
  rw [this, hc]
theorem evalAtPrime_mk (h : IsOver ρ w x)
    (c : HomogeneousLocalization.NumDenSameDeg (ProjSpace.grading A N)
      x.asHomogeneousIdeal.toIdeal.primeCompl) :
    evalAtPrime h (HomogeneousLocalization.mk c) = evalAt ρ w c.num / evalAt ρ w c.den := by
  apply (algebraMap ℂ (RatFunc ℂ)).injective
  rw [algebraMap_evalAtPrime, atPrimeToRatFunc_mk]
theorem isUnit_of_evalAtPrime_ne_zero (h : IsOver ρ w x)
    {y : HomogeneousLocalization.AtPrime (ProjSpace.grading A N) x.asHomogeneousIdeal.toIdeal}
    (hy : evalAtPrime h y ≠ 0) : IsUnit y := by
  obtain ⟨c, rfl⟩ := HomogeneousLocalization.mk_surjective y
  rw [evalAtPrime_mk, div_ne_zero_iff] at hy
  have hnum : (c.num : MvPolynomial (Fin (N + 1)) A) ∈ x.asHomogeneousIdeal.toIdeal.primeCompl :=
    fun hm => hy.1 ((h _ _ c.num.2).1 hm)
  rw [← HomogeneousLocalization.isUnit_iff_isUnit_val, HomogeneousLocalization.val_mk,
    Localization.mk_eq_mk']
  refine isUnit_of_mul_isUnit_left (y := algebraMap (MvPolynomial (Fin (N + 1)) A)
    (Localization.AtPrime x.asHomogeneousIdeal.toIdeal) (c.den : MvPolynomial (Fin (N + 1)) A)) ?_
  rw [IsLocalization.mk'_spec]
  exact IsLocalization.map_units _ ⟨_, hnum⟩
def evalStalkProj (h : IsOver ρ w x) : (projectiveSpace A N).presheaf.stalk x →+* ℂ :=
  (evalAtPrime h).comp (Proj.stalkIso (ProjSpace.grading A N) x).hom.hom
theorem isUnit_of_evalStalkProj_ne_zero (h : IsOver ρ w x)
    {y : (projectiveSpace A N).presheaf.stalk x} (hy : evalStalkProj h y ≠ 0) : IsUnit y := by
  have hu := isUnit_of_evalAtPrime_ne_zero h hy
  exact (isUnit_map_iff (Proj.stalkIso (ProjSpace.grading A N) x).commRingCatIsoToRingEquiv y).1 hu
namespace ProjScheme
variable (X : ProjScheme A N)
def evalStalk {p : X.X} (h : IsOver ρ w (X.ι.base p)) : X.X.presheaf.stalk p →+* ℂ :=
  RingHom.liftOfSurjective (X.ι.stalkMap p).hom (X.ι.stalkMap_surjective p)
    ⟨evalStalkProj h, fun y hy => by
      rw [RingHom.mem_ker] at hy ⊢
      by_contra hne
      have hu := (isUnit_of_evalStalkProj_ne_zero h hne).map (X.ι.stalkMap p).hom
      rw [hy, isUnit_zero_iff] at hu
      exact zero_ne_one hu⟩
end ProjScheme
end
end GroundTheory.Heights₂.Heights


