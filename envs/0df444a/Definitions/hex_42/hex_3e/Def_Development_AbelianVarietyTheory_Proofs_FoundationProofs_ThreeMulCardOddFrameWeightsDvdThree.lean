-- Prove2me | Definitions.hex_42.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeMulCardOddFrameWeightsDvdThree
-- name    : Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThreeMulCardOddFrameWeightsDvdThree
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-27T11:36:06.944317+00:00
-- url     : https://prove2.me/theorems/423e5227-f261-4aaf-8292-83734ad564cd
-- title:
--   Three Mul Card Odd Frame Weights Dvd Three
-- statement:
--   Definitions and structural lemmas for Three Mul Card Odd Frame Weights Dvd Three, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ThreeMulCardOddFrameWeightsDvdThree.lean

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
namespace GlobalTheory.OddFrame.ThirdDiv
def uEl : SL(2, ℤ) := ⟨!![0, -1; 1, 1], by norm_num [Matrix.det_fin_two_of]⟩
noncomputable def μ : ℂ := ⟨1 / 2, Real.sqrt 3 / 2⟩
end GlobalTheory.OddFrame.ThirdDiv


