-- Prove2me | Definitions.hex_05.hex_f0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_LineExp
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_LineExp
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T15:23:46.931838+00:00
-- url     : https://prove2.me/theorems/05f05ed5-2bc4-5b58-802d-5fd68bd8769a
-- title:
--   Line Exp
-- statement:
--   Definitions and structural lemmas for Line Exp, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/AutomorphicRankinSelberg/LineExp.lean

import Definitions.hex_76.hex_85.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_AutomorphicRankinSelberg_StripInt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set CongruenceSubgroup UpperTheory.V.Af
open UpperHalfPlane hiding I
open scoped MatrixGroups ModularForm ComplexConjugate
namespace UpperTheory.V.Af.Rs
noncomputable def ex (n : ℕ) (x : ℝ) : ℂ := Complex.exp (2 * Real.pi * Complex.I * n * x)
end UpperTheory.V.Af.Rs


