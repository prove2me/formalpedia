-- Prove2me | Definitions.hex_5a.hex_38.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentSumEqZeroOfOrbitalIntegralEqZero
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CentSumEqZeroOfOrbitalIntegralEqZero
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T11:35:21.998726+00:00
-- url     : https://prove2.me/theorems/5a38efc1-5197-5c4d-a538-8dd8aaa21a24
-- title:
--   Cent Sum Eq Zero Of Orbital Integral Eq Zero
-- statement:
--   Definitions and structural lemmas for Cent Sum Eq Zero Of Orbital Integral Eq Zero, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CentSumEqZeroOfOrbitalIntegralEqZero.lean

import Mathlib
import Definitions.hex_69.hex_1a.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_TraceDefinitePairsEqAutomorphicTrace
import Definitions.hex_d1.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KottwitzPointCountOneClassCommensurable
import Definitions.hex_b7.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompactOpenLevelConjCommensurableStatement
import Definitions.hex_54.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitarySimilitudeIntegralSubgroupCommensuratedFrStatement
import Definitions.hex_e6.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteDoubleCosetDefiniteHermitianFormLevelStatement
import Definitions.hex_96.hex_61.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DefiniteFormStabilizerFiniteAwayFromPStatement
import Definitions.hex_4e.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeTestProductSupportFiniteLeftCosetsStatement
import Definitions.hex_c4.hex_35.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SimilitudePairAdelicProdUnramifiedEmbeddingInjec
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKRes GlobalTheory.LKMid GlobalTheory.LKCount
open scoped TensorProduct Classical
noncomputable section
namespace GlobalTheory.DefVanish
section Generic
variable {Γ H : Type} [Group Γ] [Group H]
end Generic
end GlobalTheory.DefVanish
namespace GlobalTheory.DefVanish
variable {p : ℕ} [Fact p.Prime]
end GlobalTheory.DefVanish
open scoped Pointwise
namespace GlobalTheory.DefVanish
end GlobalTheory.DefVanish


