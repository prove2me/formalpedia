-- Prove2me | Definitions.hex_d5.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SenUnramifiedCharacterPeriod
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SenUnramifiedCharacterPeriod
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:05:34.58193+00:00
-- url     : https://prove2.me/theorems/d5bb8130-ce4b-5e7d-9188-a7cf229d07af
-- title:
--   Sen Unramified Character Period
-- statement:
--   Definitions and structural lemmas for Sen Unramified Character Period, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SenUnramifiedCharacterPeriod.lean

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_69.hex_7f.Def_GroundTheory_PAdicHodge_BCrisEigenChar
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
open GroundTheory.LocalField GroundTheory.PAdicHodge GroundTheory.PAdicHodge.EigenWitt GroundTheory.PAdicHodge.EigenChar
end GlobalTheory.CompanionTheory.LTPer


