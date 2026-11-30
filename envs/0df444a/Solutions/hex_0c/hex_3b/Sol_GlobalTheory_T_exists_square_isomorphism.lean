-- Prove2me | solution 1 for GlobalTheory.T.exists_square_isomorphism
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T17:18:38.078837+00:00
-- url     : https://prove2.me/submissions/a0e76cd9-a8cd-4a8e-9667-748d455b5d05

import Mathlib
import Definitions.hex_33.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphism
import Mathlib
import Definitions.hex_43.hex_d6.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_SiegelReframe
import Definitions.hex_90.hex_39.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSquareIsomorphismStatement
import Theorems.hex_61.hex_e5.Thm_GlobalTheory_SquareIso_exists_squareIso


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open scoped Real ContDiff
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ {g : ℕ} {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] [FiniteDimensional ℂ E] {B : Set E} {τ : E → Matrix (Fin g) (Fin g) ℂ}, IsPeriodMap B τ → ∀ (j : Fl g → Pt E g → ℂ) (r : E → ℂ), IsFactor B τ (stdLat g) j → (∃ ι, IsBundleIso B τ (stdLat g) (mulPullFactor (-1) j) j ι) → IsRigidification B r → InducesPolarisation B τ (stdLat g) j → ∀ n : ℤ, ∃ φ, IsSquareIso B τ j r n φ := by
  first | exact @GlobalTheory.SquareIso.exists_squareIso | exact GlobalTheory.SquareIso.exists_squareIso | (intros; apply GlobalTheory.SquareIso.exists_squareIso <;> assumption)
end _root_.GlobalTheory.T
