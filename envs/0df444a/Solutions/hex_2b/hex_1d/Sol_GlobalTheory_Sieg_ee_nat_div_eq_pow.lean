-- Prove2me | solution 1 for GlobalTheory.Sieg.ee_nat_div_eq_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T11:54:20.289371+00:00
-- url     : https://prove2.me/submissions/d1726824-fafc-477c-904a-d3147f0e332a

import Mathlib
import Definitions.hex_bd.hex_0f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Imports
import Definitions.hex_74.hex_a0.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasQIff
import Definitions.hex_13.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CthFacMultipliable
import Definitions.hex_87.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SmoothedThetaQProductDistributionRelation

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped UpperHalfPlane MatrixGroups Manifold
open GlobalTheory.Sieg GlobalTheory.QFam
open GlobalTheory GlobalTheory.Sieg
open scoped UpperHalfPlane MatrixGroups Manifold
namespace GlobalTheory.Sieg
namespace _root_.GlobalTheory.Sieg
theorem _root_.solution (m j : ℕ) :
    _root_.GlobalTheory.Sieg.ee ((j : ℂ) / m) = Complex.exp (2 * Real.pi * Complex.I / m) ^ j := by
  rw [_root_.GlobalTheory.Sieg.ee, ← Complex.exp_nat_mul]
  congr 1
  ring
end _root_.GlobalTheory.Sieg
end GlobalTheory.Sieg
