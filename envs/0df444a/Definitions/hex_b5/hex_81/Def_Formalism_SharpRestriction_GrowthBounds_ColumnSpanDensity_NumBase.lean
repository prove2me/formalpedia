-- Prove2me | Definitions.hex_b5.hex_81.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_NumBase
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T09:16:08.5871+00:00
-- url     : https://prove2.me/theorems/b581f850-a81c-577b-ac7a-2e3d46195a0c
-- title:
--   Num Base
-- statement:
--   Definitions and structural lemmas for Num Base, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/NumBase.lean

import Definitions.hex_e4.hex_24.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RhoLowerBoundLargeConductor
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree
def Cst.TLP (K : Cst) : ℝ := max (max 108 (8 * K.CA + 93)) (max 1 (1 / K.C₀ ^ 2))
structure Base (K : Cst) (CH : ℝ) (X : Dat) : Prop where
  hY : 1 ≤ X.Y
  hN2 : (2 : ℝ) ≤ X.N
  hns : (numSeg X.TT : ℝ) ≤ X.N
  hN1 : (1 : ℝ) ≤ X.N₁
  hk5 : (5 : ℝ) ≤ X.k
  hp25 : (25 : ℝ) ≤ X.p
  hkp : X.k ≤ X.p
  hQ : (1 : ℝ) ≤ (X.p : ℝ) ^ X.G'
  hb8 : (8 : ℝ) ≤ X.b'
  hpa : (X.p : ℝ) * X.b' < X.ar
  haa : X.ar ≤ X.a
  haa1 : (X.a : ℝ) < X.ar + 1
  hL1 : 1 ≤ Real.logb X.p X.ar
  hlog1 : 1 ≤ Real.log X.ar
  hLa1 : 1 ≤ LaI K.C₀ X.N₁ X.ar
  hNk : (X.N : ℝ) ≤ X.k
  sq_level_le_degree : (X.N₁ : ℝ) ^ 2 ≤ X.k
  hsz : ∀ w u : ℝ, 0 ≤ w → w ≤ X.k ^ 3 * X.N * ((X.p : ℝ) ^ X.G') ^ 4 * X.Y → 0 ≤ u →
    u ≤ (X.cStar : ℝ) + X.N * X.ccl + X.n' * X.ccl → CH * w * u ≤ X.b'
end Formalism.MainNotions.flipOneThree.Pf
end


