-- Prove2me | Definitions.hex_60.hex_d4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateLimitCongruenceStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateLimitCongruenceStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:19:06.036161+00:00
-- url     : https://prove2.me/theorems/60d4c517-f5e3-5b06-92cb-9b9491437e0c
-- title:
--   Lubin Tate Iterate Limit Congruence Statement
-- statement:
--   Definitions and structural lemmas for Lubin Tate Iterate Limit Congruence Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateIterateLimitCongruenceStatement.lean

import Mathlib
import Definitions.hex_99.hex_31.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateIterateLimitCongruence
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


