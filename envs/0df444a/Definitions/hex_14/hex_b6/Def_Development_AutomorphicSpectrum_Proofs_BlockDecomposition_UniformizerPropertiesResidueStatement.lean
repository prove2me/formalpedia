-- Prove2me | Definitions.hex_14.hex_b6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPropertiesResidueStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPropertiesResidueStatement
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:35:16.010855+00:00
-- url     : https://prove2.me/theorems/14b6c876-3480-53d2-9a45-ea0abf4d74b5
-- title:
--   Uniformizer Properties Residue Statement
-- statement:
--   Definitions and structural lemmas for Uniformizer Properties Residue Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UniformizerPropertiesResidueStatement.lean

import Mathlib
import Definitions.hex_c8.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UniformizerPropertiesResidue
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


