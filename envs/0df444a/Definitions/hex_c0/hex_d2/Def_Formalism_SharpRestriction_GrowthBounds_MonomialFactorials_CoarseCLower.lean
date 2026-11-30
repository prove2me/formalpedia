-- Prove2me | Definitions.hex_c0.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CoarseCLower
-- name    : Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CoarseCLower
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T16:08:01.308741+00:00
-- url     : https://prove2.me/theorems/c0d29298-fdbd-54ca-a68f-92b835702b62
-- title:
--   Coarse CLower
-- statement:
--   Definitions and structural lemmas for Coarse CLower, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MonomialFactorials/CoarseCLower.lean

import Definitions.hex_3a.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_KappaZeroNonneg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
structure SegFacts (C0 CE1 CE2 : ℝ) (X : flipOneThree.Inst) : Prop where
  hF : HIFacts C0 X
  kP : ∀ i, ((X.r : ℝ) + 1) * ((X.S C0 CE1 CE2).P X.p i : ℝ) ≤ X.L.b'
  P1 : ∀ i, 1 ≤ (X.S C0 CE1 CE2).P X.p i
  PQ : ∀ i, (X.S C0 CE1 CE2).P X.p i ≤ (X.S C0 CE1 CE2).Qj X.p
  La4 : 4 * X.L.La C0 < (X.r : ℝ) + 1
  E0 : 0 ≤ (X.S C0 CE1 CE2).E0
  bTop : ∀ i, ((X.S C0 CE1 CE2).bTop i : ℝ) ≤ 5 / 2 * X.L.b'
  kb : ((X.r : ℝ) + 1) * X.L.b' ≤ (X.L.a : ℝ) / 4
  Y1 : 1 ≤ X.L.Y
  xa0 : 0 ≤ X.xa
  xa : X.xa ≤ 2 * X.L.J0 C0
section Coarse
variable (hS : SegFacts C0 CE1 CE2 X)
include hS
end Coarse
end Formalism.MainNotions.G.SymmetricFormBlocks
end


