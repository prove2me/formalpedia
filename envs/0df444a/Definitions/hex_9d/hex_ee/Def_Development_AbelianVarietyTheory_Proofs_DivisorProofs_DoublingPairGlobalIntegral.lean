-- Prove2me | Definitions.hex_9d.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairGlobalIntegral
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairGlobalIntegral
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-10T11:14:28.694006+00:00
-- url     : https://prove2.me/theorems/9deef48c-9057-5359-9ded-192a5a935a7d
-- title:
--   Doubling Pair Global Integral
-- statement:
--   Definitions and structural lemmas for Doubling Pair Global Integral, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DoublingPairGlobalIntegral.lean

import Mathlib
import Definitions.hex_ca.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabiliserArchFiniteDecompositionStatement
import Definitions.hex_cf.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingLatticeStatement
import Definitions.hex_35.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingOrbitStatement
import Definitions.hex_4e.hex_19.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairUnfoldingMeasureStatement
import Definitions.hex_1c.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingPairStabiliserIntegralStatement
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_44.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsAut
import Definitions.hex_ba.hex_82.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RegFamOfContinuousAt
import Definitions.hex_72.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BoxC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling GlobalTheory.ThK.DblKer
open GlobalTheory.DblDatum
open GlobalTheory.DblDatum
noncomputable section
namespace GlobalTheory.DblKFin
end GlobalTheory.DblKFin
end


