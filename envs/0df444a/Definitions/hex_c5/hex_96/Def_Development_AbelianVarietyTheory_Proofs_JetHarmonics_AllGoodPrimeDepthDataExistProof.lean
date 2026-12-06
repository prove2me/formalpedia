-- Prove2me | Definitions.hex_c5.hex_96.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AllGoodPrimeDepthDataExistProof
-- name    : Development_AbelianVarietyTheory_Proofs_JetHarmonics_AllGoodPrimeDepthDataExistProof
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-05T23:09:33.92009+00:00
-- url     : https://prove2.me/theorems/c596e900-94c1-555a-9869-e219bf9d04b8
-- title:
--   All Good Prime Depth Data Exist Proof
-- statement:
--   Definitions and structural lemmas for All Good Prime Depth Data Exist Proof, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/JetHarmonics/AllGoodPrimeDepthDataExistProof.lean

import Mathlib
import Definitions.hex_fb.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Jets_IsSelfOf
import Definitions.hex_cf.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_Jets_TwoPlaces
import Definitions.hex_12.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_InertPrimeDepthDataExistsAtPointsProofStatement
import Definitions.hex_c5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SplitPrimeDepthDataExistsAtPointsProofStatement
import Definitions.hex_14.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LargePrimeDepthDataExistsAtPointsProofStatement
import Definitions.hex_c2.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_PackagesExistFrobeniusComplexConjugationStatement
import Definitions.hex_6a.hex_f6.Def_Development_AutomorphicArithmetic_OrbitLabellings_ExistsPkgCsOfDegreeBoundAtInertPrimes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped BigOperators TensorProduct
open Classical NumberField IsDedekindDomain Formalism.L2.FormalSeriesBounds Formalism.IncomingBounds Formalism.L2.Pj Formalism.L2.DIV Formalism.BasicNotions GlobalTheory.RowLaw GlobalTheory.RowAt GlobalTheory.GoodDepth
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
namespace GlobalTheory
end GlobalTheory


