-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.contOn_cGS
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T16:10:29.765518+00:00
-- url     : https://prove2.me/submissions/8335330c-7a59-4478-ba08-56971ed1cf15

import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Definitions.hex_8c.hex_23.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosB
import Theorems.hex_2f.hex_37.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_mulS_mem
import Theorems.hex_b7.hex_eb.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_cont_sP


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
theorem _root_.solution (H : Hyp D) {c : Mat k r → ℂ} {C a : ℝ} (hc : Coef c C a) :
    ContinuousOn (fun w : Mt k r × (Mt k r × Mt k r) => c (Matrix.of w.1 * sP w.2)) (GS D.z) :=
  hc.cont.comp ((continuous_fst (X := Mt k r) (Y := Mt k r × Mt k r)).matrix_mul
    (cont_sP.comp continuous_snd)).continuousOn fun w hw => mulS_mem D H hw.1 hw.2
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
