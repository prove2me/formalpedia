-- Prove2me | Definitions.hex_96.hex_69.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateEndomorphismSeriesExists
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTateEndomorphismSeriesExists
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T23:03:43.171978+00:00
-- url     : https://prove2.me/theorems/9669f1b2-4909-57af-9d7e-6af810da5703
-- title:
--   Lubin Tate Endomorphism Series Exists
-- statement:
--   Definitions and structural lemmas for Lubin Tate Endomorphism Series Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTateEndomorphismSeriesExists.lean

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_cd.hex_e7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ValuationLtOneOfEq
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
set_option maxSynthPendingDepth 1
namespace GlobalTheory.CompanionTheory.LTPer
end GlobalTheory.CompanionTheory.LTPer


