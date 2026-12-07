-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SphTheta.InertRw.rW_of_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T20:54:49.081039+00:00
-- url     : https://prove2.me/submissions/2d331044-0370-46c8-aa14-37913741ea94

import Mathlib
import Definitions.hex_df.hex_ed.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntInd
import Definitions.hex_66.hex_80.Def_GroundTheory_LocalFields_QuadraticAbelian_WeilRepQuadratic
import Definitions.hex_81.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IntegralSubst
import Theorems.hex_58.hex_8c.Thm_GlobalTheory_CompanionTheory_SphTheta_InertRw_nsg_inv
import Theorems.hex_c1.hex_07.Thm_GroundTheory_LocalField_modulus_inv


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm Ad3 Ad3.K Ad3.K.QuadraticBaseChangeGL3 GlobalTheory.CompanionTheory.SphTheta
open GroundTheory.Automorphic.GodementSection (localChar)
open GroundTheory.Global.AdicLiesOver
open scoped ValuativeRel
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SphTheta GlobalTheory.CompanionTheory.SphTheta.InertRw
open GroundTheory.LocalField.FiltrationCocycleLiftCriterion.WeilRep
open Ad3.K.GL2LocalData (nsg rW)
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {E : Type} [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [Algebra F E] [ValuativeExtension F E] [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Fact (Module.finrank F E = 2)]
variable [MeasurableSpace E] [BorelSpace E]
variable (μ : Measure E) [μ.IsAddHaarMeasure] (χ : AddChar F Circle) (σ : E ≃ₐ[F] E)
namespace GlobalTheory.CompanionTheory.SphTheta.InertRw
theorem _root_.solution (hm : ∀ x y : F, x ≠ 0 → y ≠ 0 → nsg E (x * y) = nsg E x * nsg E y)
    (hs : ∀ x : F, x ≠ 0 → nsg E x * nsg E x = 1)
    (a b d : F) (ha : a ≠ 0) (hd : d ≠ 0) (t : Eˣ) (hdet : Algebra.norm F (t : E) = a * d) :
    rW χ σ μ 1 (a / Algebra.norm F (t : E)) b (0 / Algebra.norm F (t : E)) d
        (fun x => intInd (x * (t : E))) 1
      = (((modulus d : ℝ)⁻¹ : ℝ) : ℂ) * nsg E d * (χ (b / d) : ℂ)
        * intInd ((t : E) * algebraMap F E d⁻¹) := by
  have hA : a / Algebra.norm F (t : E) = d⁻¹ := by
    rw [hdet]
    field_simp
  have hN1 : Algebra.norm F (1 : E) = 1 := map_one _
  have hb : d⁻¹ * b * 1 = b / d := by
    rw [mul_one, div_eq_mul_inv, mul_comm]
  unfold rW
  rw [zero_div, if_pos rfl, hA, nsg_inv hm hs hd, modulus_inv, hN1, hb]
  beta_reduce
  rw [mul_one, mul_comm (algebraMap F E d⁻¹)]
  push_cast
  ring
end GlobalTheory.CompanionTheory.SphTheta.InertRw
