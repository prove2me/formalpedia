-- Prove2me | Definitions.hex_2f.hex_30.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
-- name    : Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_DfcHigh
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T09:30:43.70648+00:00
-- url     : https://prove2.me/theorems/2f303991-1db8-4f66-8307-e1ad9183f8e3
-- title:
--   Dfc High
-- statement:
--   Definitions and structural lemmas for Dfc High, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/LogarithmicSums/DfcHigh.lean

import Definitions.hex_59.hex_77.Def_Formalism_SharpRestriction_GrowthBounds_LogarithmicSums_PrimeRpowNegLevelLe
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.MainNotions.G
namespace Formalism.MainNotions.AuxBlock8.Pf.G5
variable {D : D7} {L : SizeData₂ D}
open Classical in

def dropI (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (p : ℕ) : ℝ :=
  if L.sc.x ^ (-L.sc.eps) < Sig X K a b p then 1 else 0
def Dfc (X : Inst D L) (K : Consts) (a b : HH D → ℤ) (p : ℕ) : ℝ :=
  (∑ j ∈ SizeData₂.lifts D, ∑ s ∈ D.host.TT, askG X a b p j s) -
    ((∑ j ∈ SizeData₂.lifts D, gainP X K a b p j) - tauP X K a b p - ioP X K a b p)
end Formalism.MainNotions.AuxBlock8.Pf.G5
end


