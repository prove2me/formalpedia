-- Prove2me | Definitions.hex_ce.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeTateCharacterWeightStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeTateCharacterWeightStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:34:27.027038+00:00
-- url     : https://prove2.me/theorems/ce8755bc-30a0-5e41-86fc-385ac4cc35a9
-- title:
--   Hodge Tate Character Weight Statement
-- statement:
--   Definitions and structural lemmas for Hodge Tate Character Weight Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HodgeTateCharacterWeightStatement.lean

import Mathlib
import Definitions.hex_00.hex_25.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeTateCharacterWeight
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


