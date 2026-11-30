-- Prove2me | solution 1 for GlobalTheory.T.unitary_of_preserves_hermitianTraceForm_integralBasis
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T05:08:30.988377+00:00
-- url     : https://prove2.me/submissions/4865aa07-60e5-473e-bcef-021b46abb3e2

import Mathlib
import Definitions.hex_0e.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryOfPreservesHermitianTraceFormIntegralBasi
import Mathlib
import Definitions.hex_e9.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsRealCoord
import Definitions.hex_ce.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnitaryOfPreservesHermitianTraceFormIntegralBasiStatement
import Theorems.hex_2a.hex_c5.Thm_GlobalTheory_CuspGeo_unitary_of_trForm_zBasis


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix Formalism.MainNotions.S GlobalTheory.CuspGeo
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (I : AutInst) {N : ℕ} (e : Fin N → Fin I.n → I.E) (M : Matrix (Fin I.n) (Fin I.n) I.E), IsZBasis I e →
    (∀ i j, trForm I (M *ᵥ e i) (M *ᵥ e j) = trForm I (e i) (e j)) →
    Formalism.UG.cT (starRingEnd I.E) M * I.J * M = I.J := by
  first | exact @GlobalTheory.CuspGeo.unitary_of_trForm_zBasis | exact GlobalTheory.CuspGeo.unitary_of_trForm_zBasis | (intros; apply GlobalTheory.CuspGeo.unitary_of_trForm_zBasis <;> assumption)
end _root_.GlobalTheory.T
