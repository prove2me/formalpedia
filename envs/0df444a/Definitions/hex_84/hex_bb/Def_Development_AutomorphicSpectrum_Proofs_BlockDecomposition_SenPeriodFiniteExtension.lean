-- Prove2me | Definitions.hex_84.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SenPeriodFiniteExtension
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SenPeriodFiniteExtension
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:34.217106+00:00
-- url     : https://prove2.me/theorems/84bba987-eda1-55e3-9bf9-42805a7445a4
-- title:
--   Sen Period Finite Extension
-- statement:
--   Definitions and structural lemmas for Sen Period Finite Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SenPeriodFiniteExtension.lean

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
namespace GlobalTheory.CompanionTheory.LTPer
open GroundTheory.PAdicHodge GroundTheory.PAdicHodge.EigenChar
end GlobalTheory.CompanionTheory.LTPer


