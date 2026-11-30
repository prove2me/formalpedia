-- Prove2me | Definitions.hex_9d.hex_f8.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_ArcLiftOfLocalizationData
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T21:09:42.278739+00:00
-- url     : https://prove2.me/theorems/9df82fd6-d43d-497f-8f73-4089bd3854dd
-- title:
--   Arc Lift Of Localization Data
-- statement:
--   Definitions and structural lemmas for Arc Lift Of Localization Data, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/ArcLiftOfLocalizationData.lean

import Mathlib
import Definitions.hex_61.hex_ac.Def_Formalism_DistinguishedUnitIdeals_ArcLiftOfLocalizationData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
open PowerSeries
section gen
variable {O : Type} [CommRing O]
variable {V V' : Type} [AddCommGroup V] [Module (PowerSeries O) V] [AddCommGroup V']
  [Module (PowerSeries O) V']
def gW (γ : V →+ V) (W : Submodule (PowerSeries O) V) (h : ∀ w ∈ W, γ w ∈ W) : ↥W →+ ↥W where
  toFun w := ⟨γ w, h w w.2⟩
  map_zero' := by ext; simp
  map_add' a b := by ext; simp
end gen
section lat
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V V' : Type} [AddCommGroup V]
  [Module (PowerSeries O) V] [AddCommGroup V'] [Module (PowerSeries O) V']
end lat
section core
variable {O : Type} [CommRing O] {B : Base O} {n : ℕ} {V₁ V₂ : Type} [AddCommGroup V₁]
  [Module (PowerSeries O) V₁] [AddCommGroup V₂] [Module (PowerSeries O) V₂]
  {L₁ : Lat B n V₁} {L₂ : Lat B n V₂} {h : LatHom L₁ L₂} {c : ZMod n} {ell : ℕ}
  {Λ : PowerSeries O} {r₁ r₂ : ℕ} {S₁ : LevelData L₁ c ell Λ r₁} {S₂ : LevelData L₂ c ell Λ r₂}
end core
end Formalism.ExponentWindows.E.IteratedPhiHomomorphisms
namespace Formalism.ExponentWindows.E
open PowerSeries IteratedPhiHomomorphisms
end Formalism.ExponentWindows.E
namespace Formalism.ExponentWindows.E.CL
open PowerSeries
variable {O : Type} [CommRing O]
end Formalism.ExponentWindows.E.CL


