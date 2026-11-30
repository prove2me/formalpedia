-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity.mp_Lq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:11:24.31088+00:00
-- url     : https://prove2.me/submissions/b1aa2376-af17-4dc2-bd80-1528784a5878

import Definitions.hex_bc.hex_18.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_StSchurW
import Definitions.hex_f1.hex_84.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_UnitaryGroupStructuralFacts
import Definitions.hex_8f.hex_2f.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JPairs
import Definitions.hex_b5.hex_da.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_MultiplicityOne_JBePosA
import Theorems.hex_63.hex_8b.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_bp_sf
import Theorems.hex_d1.hex_32.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_meas_lmul
import Theorems.hex_e5.hex_4e.Thm_ReciprocityTheory_ChartRestriction_DS_Mult1_BesselPositivity_meas_conj
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod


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
variable {Wp : Type} [NormedAddCommGroup Wp] [InnerProductSpace ℂ Wp] (D : RealPlaceData k r Wp Wp)
namespace ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
theorem _root_.solution (hCI : ConjInv D) {q : Mt k r × Mt k r} (hq : q ∈ SS D.z) :
    MeasurePreserving (Lq q) (D.μW.prod D.μN) (D.μW.prod D.μN) := by
  have := bp_sf D.haarW
  have := bp_sf D.haarN
  have h1 : MeasurePreserving (lmulM (k := k) (r := r) (Matrix.of q.1)) D.μW D.μW :=
    ⟨meas_lmul _, D.haarW.left _ hq.1⟩
  have h2 : MeasurePreserving (conjM (k := k) (r := r) (Matrix.of q.1)) D.μN D.μN :=
    ⟨meas_conj _, hCI _ (Or.inl hq.1)⟩
  have h3 : MeasurePreserving (lmulM (k := k) (r := r) (Matrix.of q.2)) D.μN D.μN :=
    ⟨meas_lmul _, D.haarN.left _ hq.2⟩
  exact h1.prod (h3.comp h2)
end ReciprocityTheory.ChartRestriction.DS.Mult1.BesselPositivity
