-- Prove2me | Definitions.hex_d1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisActionPeriodProductStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisActionPeriodProductStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:36:28.042932+00:00
-- url     : https://prove2.me/theorems/d1bcd1a0-6a56-5ba5-ad1a-66c2403ca92a
-- title:
--   Galois Action Period Product Statement
-- statement:
--   Definitions and structural lemmas for Galois Action Period Product Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisActionPeriodProductStatement.lean

import Mathlib
import Definitions.hex_cb.hex_7a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisActionPeriodProduct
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


