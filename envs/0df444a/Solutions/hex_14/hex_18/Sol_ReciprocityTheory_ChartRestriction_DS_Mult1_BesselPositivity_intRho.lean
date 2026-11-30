-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.intRho
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T15:21:15.583934+00:00
-- url     : https://prove2.me/submissions/db3e737a-0b18-49ff-9e98-2e482b3a4a69

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_34.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_AB_pos
import Theorems.hex_f5.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_rpow_shift
import Theorems.hex_c5.hex_bf.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_meas_rhoS
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_40.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_ae_SS
import Theorems.hex_c0.hex_3f.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_sP_mem
import Theorems.hex_9d.hex_b0.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_ConjugateNormInequalities_gN_nonneg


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
theorem _root_.solution (H : Hyp D) {x : Mat k r} (hx : x ∈ GV k r) :
    Integrable (fun q => rho (x * sP q)) (D.μW.prod D.μN) := by
  refine ((H.sint (AB k r) le_rfl).const_mul ((cc k r * gN x) ^ AB k r)).mono'
    (meas_rhoS x).aestronglyMeasurable ?_
  filter_upwards [ae_SS D] with p hp
  rw [rho, Real.norm_of_nonneg (Real.rpow_nonneg (ConjugateNormInequalities.gN_nonneg _) _)]
  exact rpow_shift H.gl hx (sP_mem H.cg hp) AB_pos.le
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
