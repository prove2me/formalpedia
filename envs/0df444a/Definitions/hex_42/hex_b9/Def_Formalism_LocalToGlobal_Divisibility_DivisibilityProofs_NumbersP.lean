-- Prove2me | Definitions.hex_42.hex_b9.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
-- name    : Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_NumbersP
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-03T09:14:10.079644+00:00
-- url     : https://prove2.me/theorems/42b9aece-697b-58d3-b965-207affe52425
-- title:
--   Numbers P
-- statement:
--   Definitions and structural lemmas for Numbers P, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Divisibility/DivisibilityProofs/NumbersP.lean

import Definitions.hex_a2.hex_07.Def_Formalism_LocalToGlobal_Divisibility_NumbersLemmas
import Definitions.hex_78.hex_dd.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_PlaceSumSquares
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace Formalism.L2.DIV
open Formalism.BasicNotions Formalism.FrobeniusOrbits NumberField IsDedekindDomain
open scoped BigOperators
section LP
variable (l d : ℕ) [NeZero d] (Ds : ZMod d → ℝ)
def cycSum (n : ℕ) (s : ZMod d) : ℝ :=
  ∑ k ∈ Finset.range n, (-1 : ℝ) ^ k * (((l : ℝ)⁻¹) ^ (k + 1) * Ds (s - (k : ZMod d)))
end LP
namespace NumDatum
variable (N : NumDatum)
end NumDatum
section Places
variable {K : Type} [Field K] [NumberField K]
end Places
end Formalism.L2.DIV


