-- Prove2me | solution 1 for GlobalTheory.LKMid.triv_quot
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T18:51:44.908552+00:00
-- url     : https://prove2.me/submissions/cbe4f715-3cc3-4c7b-b043-e91d40dc8d34

import Mathlib
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_7a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianTripleTrivializationsDifferByGroupPoint
import Theorems.hex_62.hex_31.Thm_GlobalTheory_LKMid_quot_mul_star

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
open GlobalTheory GlobalTheory.LKMid
namespace GlobalTheory.LKMid
theorem _root_.solution : ∀ (p : ℕ) [Fact p.Prime] (G : HTGroup p) (R : Type) [CommRing R] [Algebra ℚ R] (β : G.C)
    (x x' : (R ⊗[ℚ] G.C)ˣ) (t t' : Rˣ), Triv G R β x t → Triv G R β x' t' →
    ∃ g : UPts G.star R, (g : (R ⊗[ℚ] G.C)ˣ × Rˣ).1 = x' * x⁻¹ := by
  intro p _ G R _ _ β x x' t t' hx hx'
  exact ⟨⟨(x' * x⁻¹, t' * t⁻¹), quot_mul_star (starT G.star R) (inC G R β) x x' t t' hx hx'⟩, rfl⟩
end GlobalTheory.LKMid
