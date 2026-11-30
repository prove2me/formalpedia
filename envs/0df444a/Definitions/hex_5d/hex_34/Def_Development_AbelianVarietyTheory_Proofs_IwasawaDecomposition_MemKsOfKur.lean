-- Prove2me | Definitions.hex_5d.hex_34.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKsOfKur
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemKsOfKur
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-28T13:25:15.449169+00:00
-- url     : https://prove2.me/theorems/5d34fd20-9da9-5f6e-aa19-aa2218c52e58
-- title:
--   Mem Ks Of Kur
-- statement:
--   Definitions and structural lemmas for Mem Ks Of Kur, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MemKsOfKur.lean

import Mathlib
import Definitions.hex_e6.hex_50.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_GoodChi
import Definitions.hex_c1.hex_62.Def_Development_AutomorphicArithmetic_PrimeDiscriminants_InertGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions GlobalTheory.Mem GlobalTheory.MemN NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Polynomial
namespace GlobalTheory.MemN.SelfGood
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.MemN.SelfGood


