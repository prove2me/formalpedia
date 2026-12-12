-- Prove2me | Definitions.hex_7f.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountConjIdealEqCount
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountConjIdealEqCount
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-12T12:49:22.557607+00:00
-- url     : https://prove2.me/theorems/7f841b40-8928-517f-abce-a065a0f8daf0
-- title:
--   Count Conj Ideal Eq Count
-- statement:
--   Definitions and structural lemmas for Count Conj Ideal Eq Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/CountConjIdealEqCount.lean

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_64.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaIntegralLinearInPolynomialDatum
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
namespace GlobalTheory.ThK.ThetaLinSum
end GlobalTheory.ThK.ThetaLinSum


