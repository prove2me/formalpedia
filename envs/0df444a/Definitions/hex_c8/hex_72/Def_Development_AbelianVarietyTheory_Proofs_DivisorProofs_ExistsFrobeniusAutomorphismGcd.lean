-- Prove2me | Definitions.hex_c8.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusAutomorphismGcd
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrobeniusAutomorphismGcd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T20:21:37.935712+00:00
-- url     : https://prove2.me/theorems/c8723732-4830-5d97-9314-81fb5b936004
-- title:
--   Exists Frobenius Automorphism Gcd
-- statement:
--   Definitions and structural lemmas for Exists Frobenius Automorphism Gcd, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrobeniusAutomorphismGcd.lean

import Mathlib
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobeniusPowRootOfUnity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.DiscreteGroups.LocalClassField GlobalTheory.LKRes GlobalTheory.LKRes.ResSplit
namespace GlobalTheory.LKRes.ResSplit.Tau
variable {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
end GlobalTheory.LKRes.ResSplit.Tau


