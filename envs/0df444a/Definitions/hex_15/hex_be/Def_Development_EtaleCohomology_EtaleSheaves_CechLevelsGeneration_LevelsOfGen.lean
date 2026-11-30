-- Prove2me | Definitions.hex_15.hex_be.Def_Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_LevelsOfGen
-- name    : Development_EtaleCohomology_EtaleSheaves_CechLevelsGeneration_LevelsOfGen
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T20:04:50.740559+00:00
-- url     : https://prove2.me/theorems/15be424a-7b68-5d49-bdbc-d3a79e98888c
-- title:
--   Levels Of Gen
-- statement:
--   Definitions and structural lemmas for Levels Of Gen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CechLevelsGeneration/LevelsOfGen.lean

import Definitions.hex_8a.hex_51.Def_Development_EtaleCohomology_EtaleSheaves_CechLevels_CechLevelsOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.LevelsPf
open LateralTheory.E.CechLevelsPf
def LevelsGen : Prop := ∀ (A A' : Type) [CommRing A] [CommRing A'] (φ : A →+* A') (I : Ideal A) (p : SimplexCategoryᵒᵖ),
  ∃ (B : Type) (_ : CommRing B) (χ : A →+* B) (ι : Type) (l : ι → (A' →+* B)), (∀ i, (l i).comp φ = χ) ∧
    Subring.closure (⋃ i, Set.range (l i)) = ⊤ ∧ Nonempty (Arrow.mk ((psi φ I).app p) ≅
      Arrow.mk (yoneda.map (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.map χ))))))
end LateralTheory.E.LevelsPf


