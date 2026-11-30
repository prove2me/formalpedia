-- Prove2me | Definitions.hex_1d.hex_37.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
-- name    : Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_LevelsModConstIffOfDownDown
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-27T19:16:37.984576+00:00
-- url     : https://prove2.me/theorems/1d371410-f8aa-4e4a-9062-5eaf5b532f42
-- title:
--   Levels Mod Const Iff Of Down Down
-- statement:
--   Definitions and structural lemmas for Levels Mod Const Iff Of Down Down, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/DistinguishedUnitIdeals/DistinguishedOrderProofs/LevelsModConstIffOfDownDown.lean

import Mathlib
import Definitions.hex_81.hex_f6.Def_Formalism_DistinguishedUnitIdeals_CoprimeProd
import Definitions.hex_15.hex_50.Def_Formalism_DistinguishedUnitIdeals_DistinguishedOrderProofs_GroundTheory
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.ExponentWindows
namespace TwoDown
open PowerSeries
section Coord
variable {O : Type} [CommRing O] {r : ℕ}
def coordA (b : Module.Basis (Fin r) O (Fin r → O)) (j : Fin r) (w : Fin r → PowerSeries O) :
    PowerSeries O :=
  ∑ i, C (b.repr (Pi.single i 1) j) * w i
end Coord
section PID
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
end PID
section Ideals
variable {O : Type} [CommRing O] (ϖ : O)
def SatSpan (f : PowerSeries O) : Prop :=
  ∀ (N : ℕ) (z : PowerSeries O), C (ϖ ^ N) * z ∈ Ideal.span {f} → z ∈ Ideal.span {f}
variable [IsDomain O]
end Ideals
section Steps
variable {O : Type} [CommRing O] [IsDomain O] {r : ℕ}
def lamAway (p : ℕ → PowerSeries O) (H : ℕ → ℕ) (ell s : ℕ) : PowerSeries O :=
  ∏ t ∈ (Finset.range ell).erase s, p t ^ H t
end Steps
end TwoDown
open TwoDown PowerSeries
end Formalism.ExponentWindows


