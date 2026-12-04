-- Prove2me | solution 1 for GlobalTheory.Cyc.Cont.norm_OL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T00:03:44.613758+00:00
-- url     : https://prove2.me/submissions/bff6a0ee-d4c9-4176-8ce7-dfc3f3ebfb3d

import Mathlib
import Definitions.hex_30.hex_31.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_MemEurOfTeichmullerSeries
import Definitions.hex_f8.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GeomSumOneAddPrime
import Definitions.hex_4a.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsInvariantBasis
import Definitions.hex_98.hex_71.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CyclotomicFrobeniusSystemContinuationOpenDisc
import Theorems.hex_e7.hex_fa.Thm_GlobalTheory_Per_Val_mem_OL_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations GlobalTheory.Cyc PowerSeries
open GlobalTheory GlobalTheory.Cyc GlobalTheory.Cyc.Cont
variable (l : ℕ) [hl : Fact l.Prime]
variable (LL : FinExt l)
namespace GlobalTheory.Cyc.Cont
theorem _root_.solution (x : ↥(OL LL)) : ‖algebraMap ↥(OL LL) ↥LL.1 x‖ ≤ 1 :=
  (GlobalTheory.Per.Val.mem_OL_iff LL x.1).1 x.2
end GlobalTheory.Cyc.Cont
