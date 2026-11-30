-- Prove2me | solution 1 for Formalism.IndefR.Fock.Alg.aM_opPow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T19:31:17.207125+00:00
-- url     : https://prove2.me/submissions/cc8360c7-0c75-45e1-a34c-9c4c3c5c3356

import Definitions.hex_f2.hex_a1.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_UnitBracket
import Definitions.hex_44.hex_b3.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_TraceSingleMulSingle
import Theorems.hex_b5.hex_04.Thm_Formalism_IndefR_Fock_Alg_opPow_eq
import Theorems.hex_5e.hex_99.Thm_Formalism_IndefR_Fock_Alg_opPow_of_list
import Theorems.hex_9c.hex_23.Thm_Formalism_IndefR_Fock_Alg_aM_lpow
import Theorems.hex_b8.hex_75.Thm_Formalism_IndefR_Fock_Alg_toMultiset_sub_single

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.IndefR.Datum Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Fock Formalism.IndefR.Fock.Alg
open Formalism.IndefR.Fock.Sk
variable {ι X : Type} [DecidableEq ι] {Sm : Set (X → ℂ)} {aP aM : ι → (X → ℂ) → (X → ℂ)} {v : X → ℂ}
namespace Formalism.IndefR.Fock.Alg
theorem _root_.solution (h : IsCCR Sm aP aM) (hv : v ∈ Sm) (i : ι) (hi : aM i v = 0) (k : ι →₀ ℕ) :
    aM i (opPow aP k v) = ((k i : ℕ) : ℂ) • opPow aP (k - Finsupp.single i 1) v := by
  rw [opPow_eq, aM_lpow h hv i hi, opPow_of_list h hv (k - Finsupp.single i 1) ((Finsupp.toMultiset k).toList.erase i)]
  · rw [← Multiset.coe_count, Multiset.coe_toList, Finsupp.count_toMultiset]
  · rw [← Multiset.coe_erase, Multiset.coe_toList, toMultiset_sub_single]
end Formalism.IndefR.Fock.Alg
