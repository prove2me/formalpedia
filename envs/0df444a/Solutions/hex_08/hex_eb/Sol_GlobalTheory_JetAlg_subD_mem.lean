-- Prove2me | solution 1 for GlobalTheory.JetAlg.subD_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T20:19:10.406577+00:00
-- url     : https://prove2.me/submissions/42d4a468-6c7d-446e-9d8a-1100b68e6bec

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_ed.hex_41.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_JetOperatorBideterminantBasisReprIsAlgebraic
import Theorems.hex_23.hex_15.Thm_GlobalTheory_JetAlg_X_mem
import Theorems.hex_64.hex_df.Thm_GlobalTheory_JetAlg_aeval_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.Ker MvPolynomial
noncomputable section
open GlobalTheory GlobalTheory.JetAlg
open Formalism.L2.DIV Formalism.BasicNotions
variable {ι : Type} [Fintype ι] {a b : ℕ}
namespace GlobalTheory.JetAlg
theorem _root_.solution {P : Pol ℂ ι a} (hP : P ∈ algPol (ι × Fin a × Fin a)) :
    subD ℂ ι a b P ∈ algPol ((ι × Fin b × Fin b) ⊕ DVar ι a b) := by
  unfold subD
  refine aeval_mem hP _ fun v => ?_
  split_ifs
  · exact sum_mem fun β _ => mul_mem (X_mem _) (X_mem _)
  · exact zero_mem _
end GlobalTheory.JetAlg
