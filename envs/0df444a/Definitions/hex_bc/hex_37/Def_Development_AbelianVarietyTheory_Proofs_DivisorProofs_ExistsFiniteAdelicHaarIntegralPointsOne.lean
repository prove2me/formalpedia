-- Prove2me | Definitions.hex_bc.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicHaarIntegralPointsOne
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicHaarIntegralPointsOne
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:59:21.336813+00:00
-- url     : https://prove2.me/theorems/bc3757bb-c979-5b46-b3c7-4022774b1b4e
-- title:
--   Exists Finite Adelic Haar Integral Points One
-- statement:
--   Definitions and structural lemmas for Exists Finite Adelic Haar Integral Points One, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdelicHaarIntegralPointsOne.lean

import Mathlib
import Definitions.hex_5d.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ActFromBlocks
import Definitions.hex_b5.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OfInfProjInfMulOfFinProjFin
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_ef.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarAdelicVectorsBoundsPureTensorsSlices
import Definitions.hex_0f.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MeasurableEmbeddingAdelicTupleLocalComponents
import Definitions.hex_d5.hex_37.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_RestrictedProductIntegralPureTensorEqProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix GlobalTheory.VacAny ENNReal
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.RatWeilOp
noncomputable section
namespace GlobalTheory.FinAdeleHaarNorm
open scoped RestrictedProduct Topology
end GlobalTheory.FinAdeleHaarNorm


