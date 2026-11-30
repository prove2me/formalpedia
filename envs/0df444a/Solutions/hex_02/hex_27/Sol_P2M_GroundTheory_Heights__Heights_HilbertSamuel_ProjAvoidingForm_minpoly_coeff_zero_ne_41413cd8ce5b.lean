-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_ProjAvoidingForm_minpoly_coeff_zero_ne_41413cd8ce5b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T11:32:13.946139+00:00
-- url     : https://prove2.me/submissions/86ea73ef-5316-4e6e-bb23-546c254a7cb1

import Mathlib
import Definitions.hex_e7.hex_0d.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_StatementsSegreArith
import Definitions.hex_27.hex_8a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_LemCone
import Definitions.hex_8e.hex_7b.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_InterGoodB
import Definitions.hex_62.hex_08.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_ExistsHomogeneousComponentNeZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.ArakelovGeometry
noncomputable section
set_option linter.unusedSectionVars false
variable {K : Type} [Fintype K] {ι : K → Type} [∀ k, Fintype (ι k)]
variable {Ω : Type} [Field Ω]
variable [CharZero Ω]
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
theorem _root_.solution {S : Subalgebra ℚ (Polynomial Ω)} {α : Polynomial Ω} (hα : IsIntegral S α)
    (h0 : α ≠ 0) : (minpoly S α).coeff 0 ≠ 0 := by
  intro h
  have hX := Polynomial.X_mul_divX_add (minpoly S α)
  rw [h, map_zero, add_zero] at hX
  have hdeg := minpoly.natDegree_pos hα
  have hmon : (Polynomial.divX (minpoly S α)).Monic := by
    unfold Polynomial.Monic Polynomial.leadingCoeff
    rw [Polynomial.natDegree_divX_eq_natDegree_tsub_one, Polynomial.coeff_divX, Nat.sub_add_cancel hdeg]
    exact minpoly.monic hα
  have hev : Polynomial.aeval α (Polynomial.divX (minpoly S α)) = 0 := by
    have := minpoly.aeval S α
    rw [← hX, map_mul, Polynomial.aeval_X] at this
    exact (mul_eq_zero.mp this).resolve_left h0
  have hmin := minpoly.min S α hmon hev
  rw [Polynomial.degree_eq_natDegree (minpoly.ne_zero hα), Polynomial.degree_eq_natDegree hmon.ne_zero,
    Polynomial.natDegree_divX_eq_natDegree_tsub_one] at hmin
  norm_cast at hmin
  omega
end GroundTheory.Heights₂.Heights.HilbertSamuel.ProjAvoidingForm
