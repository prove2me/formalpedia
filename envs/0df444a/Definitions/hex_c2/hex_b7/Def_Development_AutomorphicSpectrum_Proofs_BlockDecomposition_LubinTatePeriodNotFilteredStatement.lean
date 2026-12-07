-- Prove2me | Definitions.hex_c2.hex_b7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTatePeriodNotFilteredStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTatePeriodNotFilteredStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:47:10.875881+00:00
-- url     : https://prove2.me/theorems/c2b70b05-a168-5ad1-ab22-4375185d8729
-- title:
--   Lubin Tate Period Not Filtered Statement
-- statement:
--   Definitions and structural lemmas for Lubin Tate Period Not Filtered Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTatePeriodNotFilteredStatement.lean

import Mathlib
import Definitions.hex_d3.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTatePeriodNotFiltered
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


