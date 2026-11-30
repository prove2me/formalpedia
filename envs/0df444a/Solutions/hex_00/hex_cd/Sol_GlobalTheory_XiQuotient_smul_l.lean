-- Prove2me | solution 1 for GlobalTheory.XiQuotient.smul_l
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T21:19:52.75068+00:00
-- url     : https://prove2.me/submissions/8a8f85b6-3b34-4c17-bdb2-e016d5555d85

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_33.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TensorQuotientTorsionFreeComplete

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.MainNotions.LocalSituation
noncomputable section
open GlobalTheory GlobalTheory.XiQuotient
variable {l : ℕ} [Fact l.Prime]
namespace GlobalTheory.XiQuotient
theorem _root_.solution (x : Ainf l) : (l : ℤ_[l]) • x = (l : Ainf l) * x := by
  rw [Algebra.smul_def, map_natCast]
end GlobalTheory.XiQuotient
