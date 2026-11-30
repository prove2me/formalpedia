-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.ae_GS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-28T16:47:28.548863+00:00
-- url     : https://prove2.me/submissions/8889b1c8-d942-4314-86b3-daa37b09f1bf

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_40.hex_8c.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_ae_SS
import Theorems.hex_02.hex_94.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_ae_mem
import Theorems.hex_92.hex_6a.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_ae_prod_and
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
theorem _root_.solution : ∀ᵐ w ∂(D.μG.prod (D.μW.prod D.μN)), w ∈ GS D.z := by
  have := bp_sf D.haarG
  have := bp_sf D.haarW
  have := bp_sf D.haarN
  exact bp_ae_prod_and (bp_ae_mem D.haarG) (ae_SS D)
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
