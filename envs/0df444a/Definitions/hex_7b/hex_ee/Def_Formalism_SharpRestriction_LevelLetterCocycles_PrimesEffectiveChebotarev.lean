-- Prove2me | Definitions.hex_7b.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
-- name    : Formalism_SharpRestriction_LevelLetterCocycles_PrimesEffectiveChebotarev
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-27T21:52:53.674386+00:00
-- url     : https://prove2.me/theorems/7bee7f63-05cc-5078-bb5a-c7527f220359
-- title:
--   Primes Effective Chebotarev
-- statement:
--   Definitions and structural lemmas for Primes Effective Chebotarev, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/PrimesEffectiveChebotarev.lean

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_b2.hex_48.Def_Formalism_SharpRestriction_LevelLetterCocycles_ResidualIrreducibleOfTheoremThreePrime
import Definitions.hex_47.hex_0c.Def_Formalism_CyclotomicNorms_IrreducibilityOfGoodTuple
import Definitions.hex_01.hex_3f.Def_Formalism_PadicSubsetSums_StableGradedCounts_PropositionOneCentralCount
import Definitions.hex_e8.hex_f4.Def_Formalism_PadicSubsetSums_StableGradedCounts_LocalEstimateIVOfTypeSetWeight
import Definitions.hex_12.hex_1f.Def_Formalism_PadicSubsetSums_StableGradedCounts_TWCentralIdempotentIntegral
import Definitions.hex_19.hex_76.Def_Formalism_SharpRestriction_LevelLetterCocycles_PrimesOverLiterature_RayPrimeCountAllToSquarefree
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.MainNotions.N.CuspidalLatticeIdempotents
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
open scoped ComplexOrder
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial NumberField IsDedekindDomain
def CountQ (D : D7) (a : ℕ) (C ε' : ℝ) : Prop :=
  ArithmeticCylinders.MrayRay D a →
  ∀ Y : ℝ, 1 ≤ Y → C * Real.log (D.ntypes.cond : ℝ) ^ 2 ≤ Real.log Y →
    Y ^ (1 - ε') ≤ (ArithmeticCylinders.admissiblePrimesDyadic D Y : ℝ)
end Formalism.MainNotions.N.CuspidalLatticeIdempotents


