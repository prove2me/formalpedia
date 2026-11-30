-- Prove2me | Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T10:59:29.793963+00:00
-- url     : https://prove2.me/theorems/da75b5e6-797c-51a8-8f22-2e7a910ee421
-- title:
--   Column Span Numerical Facts
-- statement:
--   Definitions and structural lemmas for Column Span Numerical Facts, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/ColumnSpanNumericalFacts.lean

import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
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
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
structure ColumnSpanNumericalFacts (K : Cst) (X : Dat) : Prop where
  arnn : 0 ≤ X.ar
  uann : 0 ≤ X.ar + X.ar / (X.k * X.Y)
  blnn : 0 ≤ X.bl
  bunn : 0 ≤ X.bu
  Y1 : 1 ≤ X.Y
  N1 : 1 ≤ X.N₁
  Npos : 1 ≤ X.N
  wpos : 0 < (X.Wa 0).card ∧ 0 < (X.Wb 0).card
  below : ((X.Wa 0).card : ℝ) ^ X.N * ((X.Wb 0).card : ℝ) ^ X.N -
      ((Finset.Icc (X.a + X.ccl) X.ua).card : ℝ) ^ X.N * ((Finset.Icc (X.lb + X.ccl) X.ub).card : ℝ) ^ X.N ≤
    1 / X.Y * (((X.Wa 0).card : ℝ) ^ X.N * ((X.Wb 0).card : ℝ) ^ X.N)
  eps : 12 * (X.N : ℝ) * X.k * X.ccl / X.b' ≤ 1 / X.Y
end Formalism.MainNotions.flipOneThree.Pf
end


