-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.intF
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T15:32:23.713644+00:00
-- url     : https://prove2.me/submissions/901bb9d8-32d4-4579-9add-5a1cd4b2c043

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_b2.hex_b5.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_intG
import Theorems.hex_65.hex_f0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_isClosed_GS
import Theorems.hex_24.hex_23.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_ae_GS
import Theorems.hex_0f.hex_81.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_contOn_Kf
import Theorems.hex_2a.hex_33.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_contOn_cGS
import Theorems.hex_11.hex_77.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_pt_bd
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_20.hex_30.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_aesm_of_contOn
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
    Integrable (fun w : Mt k r × (Mt k r × Mt k r) =>
      c (Matrix.of w.1 * sP w.2) * star (c (Matrix.of w.1)) * Kf D ξ w.2) (D.μG.prod (D.μW.prod D.μN)) := by
  have := bp_sf D.haarG
  have := bp_sf D.haarW
  have := bp_sf D.haarN
  have ha2 : AB k r ≤ a / 2 := by linarith [hc.a0]
  have hM : Integrable (fun w : Mt k r × (Mt k r × Mt k r) => (C ^ 2 * ‖ξ‖ ^ 2 * (cc k r)⁻¹ ^ (-(a / 2))) *
      (gN (Matrix.of w.1 : Mat k r) ^ (-(a / 2)) * gN (sP w.2) ^ (-(a / 2)))) (D.μG.prod (D.μW.prod D.μN)) :=
    ((intG D H.gi ha2).mul_prod (H.sint _ ha2)).const_mul _
  refine hM.mono' ?_ ?_
  · refine aesm_of_contOn (isClosed_GS D H) ?_ (ae_GS D)
    exact ((contOn_cGS D H hc).mul (continuous_star.comp_continuousOn
      (hc.cont.comp continuous_fst.continuousOn fun w hw => hw.1))).mul
      ((contOn_Kf D ξ).comp continuous_snd.continuousOn fun w hw => hw.2)
  · filter_upwards [ae_GS D] with w hw
    rw [norm_mul, norm_mul, norm_star]
    exact pt_bd D H hc ξ hw.1 hw.2
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
