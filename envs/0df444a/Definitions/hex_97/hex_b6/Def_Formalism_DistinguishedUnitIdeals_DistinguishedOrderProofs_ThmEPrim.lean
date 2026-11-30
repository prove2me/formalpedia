-- Prove2me | Definitions.hex_97.hex_b6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEPrim
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:12:08.915708+00:00
-- url     : https://prove2.me/theorems/97b6e493-9f41-58d2-81d2-3aa323ef2fcf
-- title:
--   Thm EPrim
-- statement:
--   Definitions and structural lemmas for Thm EPrim, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ThmEPrim.lean

import Mathlib
import Definitions.hex_aa.hex_6a.Def_Formalism_DistinguishedUnitIdeals_FrobeniusCoboundedArc
import Definitions.hex_fa.hex_24.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GoodOf
import Definitions.hex_15.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ThmEFull
import Definitions.hex_0c.hex_51.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaCFull
import Definitions.hex_6e.hex_e6.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LemmaC
import Definitions.hex_87.hex_fb.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_Descent
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace Formalism.ExponentWindows.E.Prim
open PowerSeries
section shape
variable {O : Type} [CommRing O]
def QQ (l : O) (x : PowerSeries O) (d : ℕ) : Prop :=
  ∃ v a : PowerSeries O, IsUnit v ∧ x = v * X ^ d + C l * a
end shape
section dvr
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
noncomputable def itAlg (f : PowerSeries O →ₐ[O] PowerSeries O) :
    ℕ → (PowerSeries O →ₐ[O] PowerSeries O)
  | 0 => AlgHom.id O _
  | k + 1 => f.comp (itAlg f k)
end dvr
section ring
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
end ring
section lat
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Base O} {n : ℕ}
  [NeZero n]
end lat
section arc
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Base O} {n : ℕ}
  {V₁ V₂ : Type} [AddCommGroup V₁] [Module (PowerSeries O) V₁] [AddCommGroup V₂]
  [Module (PowerSeries O) V₂] {L₁ : Lat B n V₁} {L₂ : Lat B n V₂}
end arc
end Formalism.ExponentWindows.E.Prim
namespace Formalism.ExponentWindows.E
open PowerSeries
end Formalism.ExponentWindows.E
namespace Formalism.ExponentWindows.E.Prim
open PowerSeries IdempotentNormalFormsRhoFacts GoodPlacesAlt
section p4
variable {O : Type} [CommRing O] {B : Base O}
def GU (B : Base O) (x : PowerSeries O) : Prop := ∃ t : PowerSeries O, B.γ x = x * (1 + X * t)
variable {n : ℕ} [NeZero n] {V : Type} [AddCommGroup V] [Module (PowerSeries O) V]
end p4
end Formalism.ExponentWindows.E.Prim
namespace Formalism.ExponentWindows.E
open PowerSeries IdempotentNormalFormsRhoFacts
end Formalism.ExponentWindows.E


