-- Prove2me | Definitions.hex_ab.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodProductFiltrationLevelsStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodProductFiltrationLevelsStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:03:08.226219+00:00
-- url     : https://prove2.me/theorems/abdb2d4a-0483-5220-83ac-0d0b5db62a6b
-- title:
--   Period Product Filtration Levels Statement
-- statement:
--   Definitions and structural lemmas for Period Product Filtration Levels Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PeriodProductFiltrationLevelsStatement.lean

import Mathlib
import Definitions.hex_fc.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodProductFiltrationLevels
import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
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


