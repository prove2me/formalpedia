-- Prove2me | solution 1 for GlobalTheory.RegSS.IdemTorus.idemLin_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T07:04:17.991334+00:00
-- url     : https://prove2.me/submissions/e8ee8397-5670-4408-8027-75baa6751cf2

import Mathlib
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_a5.hex_30.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_NotCompactOfIdempotent
import Definitions.hex_7b.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SplitSubtorusOfIdempotentFamily
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv



set_option autoImplicit false
noncomputable section
open Matrix Formalism.UG GlobalTheory.IndefiniteRowSideFullHecke.CentralizerTensorForms
open scoped TensorProduct
open GlobalTheory GlobalTheory.RegSS GlobalTheory.RegSS.IdemTorus
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {ι : Type} [Fintype ι]
  [DecidableEq ι]
namespace GlobalTheory.RegSS.IdemTorus
theorem _root_.solution {s : ℕ} (p : Fin s ⊕ Fin s → Matrix n n A) (c : Fin s ⊕ Fin s → A) :
    idemLin (fun k => p k.swap) c = idemLin p (fun k => c k.swap) := by
  unfold idemLin
  congr 1
  have := Equiv.sum_comp (Equiv.sumComm (Fin s) (Fin s)) (fun k => (c k.swap - 1) • p k)
  simpa [Sum.swap_swap] using this
end GlobalTheory.RegSS.IdemTorus
