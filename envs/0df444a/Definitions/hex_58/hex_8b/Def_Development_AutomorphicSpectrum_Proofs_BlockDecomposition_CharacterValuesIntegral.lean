-- Prove2me | Definitions.hex_58.hex_8b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterValuesIntegral
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CharacterValuesIntegral
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:03:41.894575+00:00
-- url     : https://prove2.me/theorems/588b40b5-8a2c-5396-a8fb-274419b5a5e3
-- title:
--   Character Values Integral
-- statement:
--   Definitions and structural lemmas for Character Values Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CharacterValuesIntegral.lean

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal GlobalTheory.CompanionTheory.LTHodge GlobalTheory.CompanionTheory.LTPer
open scoped Classical
namespace GlobalTheory.CompanionTheory.LTPer.IntVal
open Polynomial
variable {l : ℕ} [Fact l.Prime]
end GlobalTheory.CompanionTheory.LTPer.IntVal


