-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.fubini1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T15:47:23.73988+00:00
-- url     : https://prove2.me/submissions/d5903760-8fbc-4244-a896-a02ce5419c63

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_32.hex_90.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_intF
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_63.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_sf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped InnerProductSpace ENNReal ComplexConjugate
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.Mult1 ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
open Formalism.QuantumDeterminants Formalism.FourierDecayAlt.B Formalism.FourierDecayAlt.B2 ReciprocityTheory.ChartRestriction.DS.Mult1
variable {k r : ℕ}
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] [FiniteDimensional ℂ Wp]
  (D : RealPlaceData k r Wp Wp)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution (H : Hyp D) {c : Mat k r → ℂ} {C a : ℝ} (hc : Coef c C a) (ξ : Wp) :
    ∫ p, (∫ g, c (Matrix.of g * sP p) * star (c (Matrix.of g)) ∂D.μG) * Kf D ξ p ∂(D.μW.prod D.μN) =
      ∫ g, phi D c ξ (Matrix.of g) ∂D.μG := by
  have := bp_sf D.haarG
  have := bp_sf D.haarW
  have := bp_sf D.haarN
  have hF := intF D H hc ξ
  calc _ = ∫ p, ∫ g, c (Matrix.of g * sP p) * star (c (Matrix.of g)) * Kf D ξ p ∂D.μG ∂(D.μW.prod D.μN) := by
          congr 1; funext p; rw [integral_mul_const]
    _ = ∫ g, ∫ p, c (Matrix.of g * sP p) * star (c (Matrix.of g)) * Kf D ξ p ∂(D.μW.prod D.μN) ∂D.μG :=
          integral_integral_swap hF.swap
    _ = _ := by
          congr 1; funext g; unfold phi Aq; rw [← integral_const_mul]; congr 1; funext p; ring
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
