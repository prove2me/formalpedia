-- Prove2me | Definitions.hex_d3.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTatePeriodNotFiltered
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LubinTatePeriodNotFiltered
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-07T00:27:45.921968+00:00
-- url     : https://prove2.me/theorems/d34a7825-ec4f-50a9-8199-9bdc77cdb1ee
-- title:
--   Lubin Tate Period Not Filtered
-- statement:
--   Definitions and structural lemmas for Lubin Tate Period Not Filtered, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/LubinTatePeriodNotFiltered.lean

import Mathlib
import Definitions.hex_ce.hex_30.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EvalMod
import Definitions.hex_97.hex_c7.Def_GroundTheory_PAdicHodge_ExistsGalFixCyclotomicLayerCycloCharNeOne
import Definitions.hex_d1.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_GaloisActionPeriodProductStatement
import Definitions.hex_ab.hex_db.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PeriodProductFiltrationLevelsStatement
import Definitions.hex_ce.hex_87.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HodgeTateCharacterWeightStatement
import Definitions.hex_98.hex_96.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SenUnramifiedCharacterPeriodStatement
import Definitions.hex_c9.hex_83.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SenPeriodFiniteExtensionStatement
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
end GlobalTheory.CompanionTheory.LTPer


