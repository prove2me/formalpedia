-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Relay.lie_model_free_of_smooth
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:45:19.336226+00:00
-- url     : https://prove2.me/submissions/2969b359-26b5-43d0-aecc-5e10b79187bd

import Mathlib
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_8b.hex_87.Def_Development_WeilBound_CoreStatements_HomogeneousNonvanishing_LieFree
import Definitions.hex_78.hex_b4.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelFreeOfSmooth
import Theorems.hex_94.hex_49.Thm_PositivityTheory_UnitarySelfGeneration_lie_free


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.CompanionTheory.Relay
theorem _root_.solution : ∀ (S : Scheme.{0}) (G : Over S) [GrpObj G] (g : ℕ), SmoothOfRelativeDimension g G.hom → ∀ (R : Type) [CommRing R] [IsLocalRing R] (x : Spec (CommRingCat.of R) ⟶ S) (E : Type) [AddCommGroup E] [Module R E] (M : LieModel G x E), Nonempty (Module.Basis (Fin g) R E) := by
  first | exact @PositivityTheory.UnitarySelfGeneration.lie_free | exact PositivityTheory.UnitarySelfGeneration.lie_free
end _root_.GlobalTheory.CompanionTheory.Relay
