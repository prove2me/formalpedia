-- Prove2me | solution 1 for GlobalTheory.T.affineHilbertIdealSheafOfQuotient_ideal_top
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T01:43:31.67101+00:00
-- url     : https://prove2.me/submissions/7bc786c6-1c79-4783-aacc-f28f60f7d308

import Mathlib
import Definitions.hex_4c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertIdealSheafOfQuotientIdealTop
import Mathlib
import Definitions.hex_27.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaApplyEq
import Definitions.hex_fb.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AffineHilbertIdealSheafOfQuotientIdealTopStatement
import Theorems.hex_d1.hex_92.Thm_GlobalTheory_HilbAff_xI_ideal_top


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite
open scoped TensorProduct
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (A B C : Type) [CommRing A] [CommRing B] [Algebra A B] [CommRing C] [Algebra A C] (J : Ideal (C ⊗[A] B)), (GlobalTheory.HilbAff.xI A B C J).ideal ⟨⊤, isAffineOpen_top _⟩ = J.map (GlobalTheory.HilbAff.psi A B C) := by
  first | (exact @GlobalTheory.HilbAff.xI_ideal_top) | (exact GlobalTheory.HilbAff.xI_ideal_top) | (intros; apply GlobalTheory.HilbAff.xI_ideal_top  <;> assumption)
end _root_.GlobalTheory.T
