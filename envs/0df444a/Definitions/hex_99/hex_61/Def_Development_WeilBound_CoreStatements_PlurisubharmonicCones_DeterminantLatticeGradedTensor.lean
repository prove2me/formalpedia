-- Prove2me | Definitions.hex_99.hex_61.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGradedTensor
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGradedTensor
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:48:37.181065+00:00
-- url     : https://prove2.me/theorems/996120e0-b1b4-5437-a91b-b79e3131e78a
-- title:
--   Determinant Lattice Graded Tensor
-- statement:
--   Definitions and structural lemmas for Determinant Lattice Graded Tensor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/DeterminantLatticeGradedTensor.lean

import Mathlib
import Definitions.hex_f8.hex_f5.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_DeterminantLatticeGenerator
import Definitions.hex_3a.hex_45.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrIsGenAt
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Matrix
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
namespace LevelTowerAlt
namespace N1
section
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end
end N1
open N1
end LevelTowerAlt


