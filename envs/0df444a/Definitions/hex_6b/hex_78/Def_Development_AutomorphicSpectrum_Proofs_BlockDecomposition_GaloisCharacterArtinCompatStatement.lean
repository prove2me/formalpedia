-- Prove2me | Definitions.hex_6b.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCharacterArtinCompatStatement
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCharacterArtinCompatStatement
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T02:31:46.671242+00:00
-- url     : https://prove2.me/theorems/6b781129-1325-59e1-8f41-fc28317548d8
-- title:
--   Galois Character Artin Compat Statement
-- statement:
--   Definitions and structural lemmas for Galois Character Artin Compat Statement, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/GaloisCharacterArtinCompatStatement.lean

import Mathlib
import Definitions.hex_88.hex_d9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisCharacterArtinCompat
import Definitions.hex_98.hex_bb.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__HeckeLAdicCharacterDeRham_3b9264f2cb74b969
import Definitions.hex_20.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_DeRhamJacobian_IsdRJ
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
open GlobalTheory.HeckeGal GlobalTheory.Pst GlobalTheory.TripleGal
open scoped Classical


