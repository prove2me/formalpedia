-- Prove2me | solution 1 for GlobalTheory.TorsionForm.FlatAcyc.Cross.contr_finsum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T12:22:43.353347+00:00
-- url     : https://prove2.me/submissions/30f1dd25-1a17-4a2f-b8e5-119fad147cc4

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_30.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WedgeContrSelfApply
import Definitions.hex_c6.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MixedDbarPartialCommutation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc
open scoped Real ContDiff
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.FlatAcyc GlobalTheory.TorsionForm.FlatAcyc.Cross
namespace GlobalTheory.TorsionForm.FlatAcyc.Cross
theorem _root_.solution {m : ℕ} {ι : Type} (s : Finset ι) (i : Fin m) (w : ι → Ext m) :
    contr i (∑ k ∈ s, w k) = ∑ k ∈ s, contr i (w k) := map_sum (contrR i) w s
end GlobalTheory.TorsionForm.FlatAcyc.Cross
