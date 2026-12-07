-- Prove2me | solution 1 for GlobalTheory.T.sen_admissible_representation_finite_inertia
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:10:37.40096+00:00
-- url     : https://prove2.me/submissions/66c571d6-4be0-411d-ade1-6ab0bd1cbadc

import Mathlib
import Definitions.hex_c7.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenAdmissibleRepresentationFiniteInertia
import Definitions.hex_4b.hex_9f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TwistStep
import Definitions.hex_46.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SenAdmissibleRepresentationFiniteInertiaStatement
import Theorems.hex_f6.hex_ab.Thm_GlobalTheory_PMon_senFinite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Pst GlobalTheory.PMon TensorProduct
open scoped Formalism.Per
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : SenFinite := by
  first | exact @GlobalTheory.PMon.senFinite | exact GlobalTheory.PMon.senFinite | (intros; apply GlobalTheory.PMon.senFinite <;> assumption)
end _root_.GlobalTheory.T
