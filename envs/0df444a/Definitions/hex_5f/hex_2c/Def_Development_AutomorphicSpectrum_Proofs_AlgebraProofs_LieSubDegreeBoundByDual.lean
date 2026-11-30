-- Prove2me | Definitions.hex_5f.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LieSubDegreeBoundByDual
-- name    : Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LieSubDegreeBoundByDual
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:03:09.43954+00:00
-- url     : https://prove2.me/theorems/5f2cc080-be5f-5bd9-b073-c3c1e7b19f06
-- title:
--   Lie Sub Degree Bound By Dual
-- statement:
--   Definitions and structural lemmas for Lie Sub Degree Bound By Dual, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/LieSubDegreeBoundByDual.lean

import Mathlib
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_08.hex_4a.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_GapCondExample
import Definitions.hex_bf.hex_78.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FrobeniusLatticeDegreeMulP
import Definitions.hex_da.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LinearIndependentMapVec
import Definitions.hex_4d.hex_19.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeMonoInjectiveHomStatement
import Definitions.hex_6f.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SubDegreeBotAndMaxExistsStatement
import Definitions.hex_a1.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ShortExactSubDegreeBoundStatement
import Definitions.hex_57.hex_1c.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DotDualSubDegreeAnnihilatorStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.Ar.Crv
namespace GlobalTheory.CompanionTheory.Ar.Crv.FrobEst
def dotOrth {K : Type} [Field K] {d : ℕ} (X : Submodule K (Fin d → K)) :
    Submodule K (Fin d → K) where
  carrier := {u | ∀ φ ∈ X, u ⬝ᵥ φ = 0}
  add_mem' := fun {a b} ha hb φ hφ => by rw [add_dotProduct, ha φ hφ, hb φ hφ, add_zero]
  zero_mem' := fun φ _ => zero_dotProduct φ
  smul_mem' := fun c u hu φ hφ => by rw [smul_dotProduct, hu φ hφ, smul_zero]
end GlobalTheory.CompanionTheory.Ar.Crv.FrobEst


