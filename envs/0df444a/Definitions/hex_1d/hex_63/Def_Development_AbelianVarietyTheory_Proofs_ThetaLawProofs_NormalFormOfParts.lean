-- Prove2me | Definitions.hex_1d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormOfParts
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_NormalFormOfParts
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T09:39:47.120397+00:00
-- url     : https://prove2.me/theorems/1d63297c-3819-4ccf-94dc-0a9553b42763
-- title:
--   Normal Form Of Parts
-- statement:
--   Definitions and structural lemmas for Normal Form Of Parts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaLawProofs/NormalFormOfParts.lean

import Mathlib
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_72.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HasSumPolyDerivMulProdAddMatrix
import Definitions.hex_b7.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_IsUnitOfLagrangian
import Definitions.hex_ca.hex_c8.Def_Development_AbelianVarietyTheory_Proofs_ThetaLawProofs_LintegralLintegralNormSqRiemannTheta
import Definitions.hex_1d.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_SemicharacterSqEqOneOfSymmetric
import Theorems.hex_c1.hex_30.Thm_ReciprocityTheory_ChartRestriction_G_I2_DimB_ex_add

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj MeasureTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
noncomputable section
namespace GlobalTheory.KeyNormalForm
section Normal
open Complex Matrix GlobalTheory.SiegelNormalForm
end Normal
section Change
variable {A : Over (Sp ℂ)} [GrpObj A] {L : LB A.left} {g : ℕ} (u : HolUnif A L g)
  (φ : (Fin g → ℂ) ≃L[ℂ] (Fin g → ℂ)) (Q : (Fin g → ℂ) → ℂ) (hQ : Differentiable ℂ Q)
def change : HolUnif A L g where
  ex z := u.ex (φ z)
  ex_add z w := by rw [map_add, u.ex_add]
  ex_onto := u.ex_onto.comp φ.surjective
  Λ := u.Λ.comap (φ.toLinearEquiv.toLinearMap.restrictScalars ℤ)
  ker z := u.ker _
  discrete := by
    have := u.discrete
    refine DiscreteTopology.of_continuous_injective (β := u.Λ)
      (f := fun l => ⟨φ l, l.2⟩) ((φ.continuous.comp continuous_subtype_val).subtype_mk _) ?_
    intro a b h
    exact Subtype.ext (φ.injective (congrArg Subtype.val h))
  full := by
    have h : ((u.Λ.comap (φ.toLinearEquiv.toLinearMap.restrictScalars ℤ) : Submodule ℤ _) : Set (Fin g → ℂ)) =
        (φ.symm.toLinearEquiv.toLinearMap.restrictScalars ℝ) '' u.Λ := by
      ext z
      exact ⟨fun hz => ⟨φ z, hz, φ.symm_apply_apply z⟩, by
        rintro ⟨w, hw, rfl⟩
        change φ (φ.symm w) ∈ u.Λ
        rwa [φ.apply_symm_apply]⟩
    rw [h, Submodule.span_image, u.full, Submodule.map_top, LinearMap.range_eq_top]
    exact φ.symm.surjective
  hol U f := ⟨(u.hol U f).1.preimage φ.continuous,
    (u.hol U f).2.comp φ.differentiable.differentiableOn fun _ hz => hz⟩
  fr i z := Complex.exp (Q z) * u.fr i (φ z)
  fr_hol i := hQ.cexp.differentiableOn.mul
    ((u.fr_hol i).comp φ.differentiable.differentiableOn fun _ hz => hz)
  fr_ne i z hz := mul_ne_zero (Complex.exp_ne_zero _) (u.fr_ne i _ hz)
  fr_compat i j z hz := by rw [u.fr_compat i j _ hz]; ring
end Change
section Constants
open Complex Matrix
variable {g : ℕ}
end Constants
end GlobalTheory.KeyNormalForm


