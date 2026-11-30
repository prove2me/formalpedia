-- Prove2me | solution 1 for GlobalTheory.FrameDual.adjugate_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T10:54:18.548012+00:00
-- url     : https://prove2.me/submissions/2bc3bbaa-a724-4c68-a13a-c164c6d9695e

import Mathlib
import Definitions.hex_53.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsSatFrame
import Definitions.hex_64.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDual

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh GlobalTheory.FGDepth
open GlobalTheory GlobalTheory.FrameDual
open Matrix Finset
variable {C : Type} [Field C]
namespace GlobalTheory.FrameDual
theorem _root_.solution (v : AddValuation C (WithTop ℝ)) {n : ℕ} (M : Matrix (Fin n) (Fin n) C)
    (hM : ∀ a b, IsIntV v (M a b)) (a b : Fin n) : IsIntV v (M.adjugate a b) := by
  let M' : Matrix (Fin n) (Fin n) (intSubring v) := Matrix.of fun a b => ⟨M a b, hM a b⟩
  have hMM : (intSubring v).subtype.mapMatrix M' = M := by
    ext a b; rfl
  have := RingHom.map_adjugate (intSubring v).subtype M'
  rw [hMM] at this
  rw [← this]
  exact (M'.adjugate a b).2
end GlobalTheory.FrameDual
