-- Prove2me | Definitions.hex_ba.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFamilyUnitriangularChangeOfMemFrameUnipotent
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsFamilyUnitriangularChangeOfMemFrameUnipotent
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T18:21:06.848933+00:00
-- url     : https://prove2.me/theorems/ba2303d9-7cc7-5bb0-813d-ed9ec077a3a2
-- title:
--   Is Family Unitriangular Change Of Mem Frame Unipotent
-- statement:
--   Definitions and structural lemmas for Is Family Unitriangular Change Of Mem Frame Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IsFamilyUnitriangularChangeOfMemFrameUnipotent.lean

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
namespace GlobalTheory.NFrameTri
section Gen
variable {K : Type} [CommRing K] {W : Type} [AddCommGroup W] [Module K W] {m : ℕ}
def flag (K : Type) [CommRing K] [Module K W] (f : Fin m → W) (j : ℕ) : Submodule K W :=
  Submodule.span K (f '' {a | a.val < j})
def Lowers (f : Fin m → W) (n : W ≃ₗ[K] W) : Prop :=
  ∀ j, ∀ v ∈ flag K f (j + 1), n v - v ∈ flag K f j
end Gen
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] {E : Type} [CommRing E] [Algebra F E]
  [TopologicalSpace E] [MeasurableSpace E] {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
end GlobalTheory.NFrameTri


