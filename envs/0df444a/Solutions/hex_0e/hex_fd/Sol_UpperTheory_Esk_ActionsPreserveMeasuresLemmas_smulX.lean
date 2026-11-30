-- Prove2me | solution 1 for UpperTheory.Esk.ActionsPreserveMeasuresLemmas.smulX
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-28T00:31:41.607544+00:00
-- url     : https://prove2.me/submissions/73bbfe36-284f-4264-9061-23a3fc1bd88e

import Definitions.hex_8a.hex_87.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_MultivariableReproducingFormula
import Definitions.hex_c1.hex_3e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ActionsPreserveMeasuresProof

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
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.ActionsPreserveMeasuresLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.ActionsPreserveMeasuresLemmas
theorem _root_.solution {F I Gf : Type} [Field F] [Group Gf] (D : Dat F I Gf) (g : GL (Fin 2) F) (z : D.Xs) :
    ((g : PG F) • z) = (fun v => D.r v g • z v : I → P) := rfl
end UpperTheory.Esk.ActionsPreserveMeasuresLemmas
