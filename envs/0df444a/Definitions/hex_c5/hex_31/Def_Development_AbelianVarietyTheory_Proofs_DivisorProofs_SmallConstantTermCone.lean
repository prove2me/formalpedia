-- Prove2me | Definitions.hex_c5.hex_31.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallConstantTermCone
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmallConstantTermCone
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-18T17:02:54.094026+00:00
-- url     : https://prove2.me/theorems/c53180da-20d8-516a-b36d-a8a163acac18
-- title:
--   Small Constant Term Cone
-- statement:
--   Definitions and structural lemmas for Small Constant Term Cone, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SmallConstantTermCone.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_50.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisensteinAtMinusRhoStatement
import Definitions.hex_10.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralStabilizerStatement
import Definitions.hex_79.hex_44.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralHaarStatement
import Definitions.hex_02.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBEigenIntegralMeasureStatement
import Definitions.hex_6d.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitExistenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
namespace GlobalTheory.ConeSmall
end GlobalTheory.ConeSmall
end


