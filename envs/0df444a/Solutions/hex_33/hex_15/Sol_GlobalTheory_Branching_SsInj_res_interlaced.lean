-- Prove2me | solution 1 for GlobalTheory.Branching.SsInj.res_interlaced
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T23:18:14.215589+00:00
-- url     : https://prove2.me/submissions/fbf21d87-a162-4bc1-9bd7-11b529c42f11

import Mathlib
import Definitions.hex_f4.hex_71.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_FiniteIntertwining
import Definitions.hex_cc.hex_6b.Def_Formalism_BranchSandwichDivisors_DivFromPassageAndNorm
import Definitions.hex_b9.hex_93.Def_Formalism_LocalToGlobal_Columns_PolyFn
import Definitions.hex_58.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSsIdxInjective
import Theorems.hex_d4.hex_27.Thm_GlobalTheory_Branching_SsInj_interlaced_iff
import Theorems.hex_3f.hex_24.Thm_GlobalTheory_Branching_SsInj_ps_res

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.GradedWeylDivisibility GlobalTheory.Branching
open Formalism.MainNotions.PrimeDegreeVariant (embGL Interlace)
open scoped DirectSum
noncomputable section
open GlobalTheory GlobalTheory.Branching GlobalTheory.Branching.SsInj
namespace GlobalTheory.Branching.SsInj
theorem _root_.solution {n : ℕ} (m : Fin (n + 1) × Fin (n + 1) →₀ ℕ) (hm : Interlaced m) :
    Interlaced (res m) := by
  rw [interlaced_iff] at hm ⊢
  intro l j hj a
  rw [ps_res _ _ (by omega), ps_res _ _ (by omega)]
  exact hm l.castSucc j.castSucc hj a.castSucc
end GlobalTheory.Branching.SsInj
