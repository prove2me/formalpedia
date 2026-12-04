-- Prove2me | Definitions.hex_4c.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatum
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermsSameDoubleCosetSameDatum
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:52:54.413088+00:00
-- url     : https://prove2.me/theorems/4c9d2a94-1594-56e1-9882-50a909788a6b
-- title:
--   Local Terms Same Double Coset Same Datum
-- statement:
--   Definitions and structural lemmas for Local Terms Same Double Coset Same Datum, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LocalTermsSameDoubleCosetSameDatum.lean

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_28.hex_33.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FrameDualUnipotentGroupActsUnitriangularOnto
import Definitions.hex_5a.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFrames
import Definitions.hex_80.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDatumOfTwoCongruentFramesStatement
import Definitions.hex_a6.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDatumOfTermReadOnLattice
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
namespace GlobalTheory.LocOver.SameDC
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
  {M : Model F E} {V : Type} [AddCommGroup V] [Module E V] (H : HermSp M V)
def Good (X : Submodule E V) (u : V ≃ₗ[E] V) : Prop :=
  IsUnitary H u ∧ ∀ v ∈ H.perp X, u v - v ∈ X
end GlobalTheory.LocOver.SameDC
namespace GlobalTheory.LocOver.SameDC
end GlobalTheory.LocOver.SameDC


