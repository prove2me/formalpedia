-- Prove2me | solution 1 for GlobalTheory.T.teichmullerTiltMinusOne_associated
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T11:40:26.636087+00:00
-- url     : https://prove2.me/submissions/080d681e-5a09-4cdd-b96b-f196e26930d8

import Mathlib
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerTiltMinusOneAssociated
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_21.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TeichmullerTiltMinusOneAssociatedStatement
import Theorems.hex_de.hex_a7.Thm_GlobalTheory_EpsilonAssociated_mu_associated


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP GlobalTheory.MemLoc
open scoped Formalism.Per NNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (l : ℕ) [Fact l.Prime] (e e' : OCb l), IsEps e → IsEps e' → Associated (mu e) (mu e') := by
  first | exact @GlobalTheory.EpsilonAssociated.mu_associated | exact GlobalTheory.EpsilonAssociated.mu_associated | (intros; apply GlobalTheory.EpsilonAssociated.mu_associated <;> assumption)
end _root_.GlobalTheory.T
