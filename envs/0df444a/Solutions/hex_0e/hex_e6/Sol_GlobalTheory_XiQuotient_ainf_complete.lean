-- Prove2me | solution 1 for GlobalTheory.XiQuotient.ainf_complete
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:40:10.080214+00:00
-- url     : https://prove2.me/submissions/e563ecee-5016-4b10-9162-df1765e9846b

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
theorem _root_.solution : IsAdicComplete (Ideal.span {(l : ℤ_[l])}) (Ainf l) := by
  have h : IsAdicComplete (Ideal.span {(l : Ainf l)}) (Ainf l) := inferInstance
  rw [← IsAdicComplete.map_algebraMap_iff (S := Ainf l), Ideal.map_span, Set.image_singleton,
    map_natCast]
  exact h
end GlobalTheory.XiQuotient
