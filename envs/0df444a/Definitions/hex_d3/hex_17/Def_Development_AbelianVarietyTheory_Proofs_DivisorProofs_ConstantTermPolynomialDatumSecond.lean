-- Prove2me | Definitions.hex_d3.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermPolynomialDatumSecond
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantTermPolynomialDatumSecond
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T09:31:17.061865+00:00
-- url     : https://prove2.me/theorems/d317531e-ab40-59fa-831b-e230c1c5d25a
-- title:
--   Constant Term Polynomial Datum Second
-- statement:
--   Definitions and structural lemmas for Constant Term Polynomial Datum Second, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConstantTermPolynomialDatumSecond.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_73.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedLocalLatticeThetaStatement
import Definitions.hex_8d.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentThetaPeriodStatement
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
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.CtTypLocSmall
end GlobalTheory.CtTypLocSmall


