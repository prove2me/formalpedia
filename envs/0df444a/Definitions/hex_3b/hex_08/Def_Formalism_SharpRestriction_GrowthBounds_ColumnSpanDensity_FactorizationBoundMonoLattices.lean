-- Prove2me | Definitions.hex_3b.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_FactorizationBoundMonoLattices
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T11:24:15.584763+00:00
-- url     : https://prove2.me/theorems/3b08dbaf-a0ff-457a-bf86-ea9abbcae0f5
-- title:
--   Factorization Bound Mono Lattices
-- statement:
--   Definitions and structural lemmas for Factorization Bound Mono Lattices, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/FactorizationBoundMonoLattices.lean

import Definitions.hex_46.hex_8c.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MeanDefs
import Definitions.hex_03.hex_61.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_SgSegUnique
import Definitions.hex_9a.hex_82.Def_Formalism_PolynomialDimension_DigitClassCount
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
structure FixedWeightNumericalFacts (K : Cst) (X : Dat) : Prop where
  hyp' : HypI K.C₀ K.CH X.p X.n' X.m X.TT X.G' X.N₁ X.Y (X.Yb / 2) (X.a : ℝ) X.b' X.bl X.bu X.ccl X.Dp X.cStar
  cb : CBoundI 4 X.p X.m X.TT X.a X.ccl X.cStar X.c4
  d0 : 4 * X.D0 K < X.c4
  d0nn : 0 ≤ X.D0 K
  d1 : 2 * X.D1 K < X.c4
  j0nn : 0 ≤ X.J0 K
  winA : ((X.ua + X.Jn K + X.ccl : ℕ) : ℝ) ≤ X.a + X.a / (((X.m : ℝ) + 1) * X.Y) + 2 * X.J0 K
  winB : ((X.ub + X.Jn K + X.ccl : ℕ) : ℝ) ≤ X.bu + 2 * X.J0 K
  jA : X.Jn K ≤ X.a
  jB : X.Jn K ≤ X.lb
  deg8 : (X.ua + X.Jn K + X.ccl) + (X.ub + X.Jn K + X.ccl) + 1 ≤ 8 * X.a
  m2 : 2 ≤ X.m
end Formalism.MainNotions.flipOneThree.Pf
end


