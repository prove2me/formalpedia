-- Prove2me | Definitions.hex_9d.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeFrameUnipotent
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeFrameUnipotent
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-03T18:29:30.88927+00:00
-- url     : https://prove2.me/theorems/9d6b3945-ea6a-55fe-bdf4-372625aa24c0
-- title:
--   Unitriangular Change Frame Unipotent
-- statement:
--   Definitions and structural lemmas for Unitriangular Change Frame Unipotent, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/UnitriangularChangeFrameUnipotent.lean

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG GlobalTheory.LocOver
open scoped Classical
noncomputable section
namespace GlobalTheory.LocOver.UnipLevi
open GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
  (Fr : FrameD H r) (L : Submodule M.L.O (H.Wb Fr.f))
def Gen : Set V :=
  {v | (∀ a, H.h v (Fr.es a) ∈ M.L.O) ∧ (∀ a, H.h v (Fr.e a) ∈ M.L.O) ∧
    ∃ w : ↥(H.perp (H.X Fr.f)), (w : V) = Fr.prF v ∧ H.mkW Fr.f w ∈ L}
variable {Fr L}
variable (Fr L)
variable {Fr L}
end GlobalTheory.LocOver.UnipLevi
namespace GlobalTheory.LocOver.UnipLevi
open GlobalTheory.LocOver.UnipOnto
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] {H : HermSp M V} {r : ℕ}
  (Fr : FrameD H r) (L : Submodule M.L.O (H.Wb Fr.f))
end GlobalTheory.LocOver.UnipLevi
namespace GlobalTheory.LocOver.UnipLevi
open GlobalTheory.LocOver.UnipOnto
end GlobalTheory.LocOver.UnipLevi


