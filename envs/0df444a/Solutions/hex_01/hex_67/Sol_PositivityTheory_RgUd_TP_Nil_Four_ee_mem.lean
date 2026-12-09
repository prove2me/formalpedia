-- Prove2me | solution 1 for PositivityTheory.RgUd.TP.Nil.Four.ee_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-09T20:41:45.591325+00:00
-- url     : https://prove2.me/submissions/b574b19d-c38b-476a-86d9-37f6241b0b73

import Definitions.hex_5c.hex_97.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_TranslInv
import Definitions.hex_a0.hex_2c.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceEqZeroOfQZ
import Definitions.hex_ed.hex_04.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_FourierTransforms_TraceNilpotentConeProjection
import Definitions.hex_48.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsBoxInvariantSnd
import Definitions.hex_82.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLocallyConstantAddChar
import Definitions.hex_17.hex_97.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PadicIsNonarchimedeanLocalField
import Definitions.hex_9f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AddCharConductorIntegersContinuousNeOneStatement
import Definitions.hex_ab.hex_19.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_TwistedPieces_IntegralParts_HaarFourierSupport_DistribHaarCharAdU

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
open Matrix MeasureTheory GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.TP PositivityTheory.RgUd.TP.Nil PositivityTheory.RgUd.TP.Nil.Four
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.TP
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}
  (τ : Matrix (Fin n) (Fin n) k →ₗ[k] k) (Z : Subalgebra k (Matrix (Fin n) (Fin n) k))
namespace PositivityTheory.RgUd.TP.Nil.Four
theorem _root_.solution (j : Fin (dd Z)) : ee Z j ∈ Bz Z := (bas Z j).2
end PositivityTheory.RgUd.TP.Nil.Four
