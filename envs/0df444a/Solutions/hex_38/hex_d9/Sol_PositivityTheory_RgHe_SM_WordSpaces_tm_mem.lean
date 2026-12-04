-- Prove2me | solution 1 for PositivityTheory.RgHe.SM.WordSpaces.tm_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T18:53:11.540486+00:00
-- url     : https://prove2.me/submissions/0e04342e-6255-4448-8868-7fe3c123597b

import Definitions.hex_7c.hex_3a.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpan
import Definitions.hex_ce.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_QminorInt
import Definitions.hex_71.hex_66.Def_Development_WeilBound_CoreStatements_BranchingTraces_ExistsIntertwiner
import Definitions.hex_63.hex_cf.Def_Development_WeilBound_CoreStatements_OrbitDecayEstimates_CurveDerivativeDecay_LipschitzEstimate
import Definitions.hex_a3.hex_bf.Def_Development_WeilBound_RepresentationTheoryGL_HolomorphicDiscreteSeries_WordSpans_WordSpaces
import Theorems.hex_21.hex_89.Thm_PositivityTheory_RgHe_SM_WordSpaces_one_mem_ws

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Finset
open scoped InnerProductSpace ComplexConjugate
open PositivityTheory PositivityTheory.RgHe PositivityTheory.RgHe.SM PositivityTheory.RgHe.SM.WordSpaces
open Formalism.REAL Formalism.MainNotions.S PositivityTheory.UnitaryDecomposition Formalism.FourierDecayAlt.P.CapelliAbstractCharacter CompanionTheory.D.DSIC PositivityTheory.UnitaryDecomposition.Com PositivityTheory.RgHe.SM
variable {V : Type} [AddCommGroup V] [Module ℂ V] {m : ℕ} (E : Fin m → Fin m → Module.End ℂ V)
variable {k : ℕ} (F : Fin k → Fin k → Module.End ℂ V)
namespace PositivityTheory.RgHe.SM.WordSpaces
theorem _root_.solution (hF : ∀ a b, F a b ∈ wordSpan E 1) (u : ℂ) (a b : Fin k) : Tm F u a b ∈ wordSpan E 1 := by
  unfold Tm
  refine Submodule.add_mem _ ?_ (hF a b)
  split_ifs
  · rw [Algebra.algebraMap_eq_smul_one]
    exact Submodule.smul_mem _ _ (one_mem_ws E 1)
  · exact Submodule.zero_mem _
end PositivityTheory.RgHe.SM.WordSpaces
