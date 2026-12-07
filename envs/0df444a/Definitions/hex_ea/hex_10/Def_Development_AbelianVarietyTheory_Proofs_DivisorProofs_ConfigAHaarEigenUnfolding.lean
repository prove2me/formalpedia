-- Prove2me | Definitions.hex_ea.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenUnfolding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAHaarEigenUnfolding
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:34:11.372152+00:00
-- url     : https://prove2.me/theorems/ea10fc95-cb34-5d04-a837-984dee27eb43
-- title:
--   Config AHaar Eigen Unfolding
-- statement:
--   Definitions and structural lemmas for Config AHaar Eigen Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAHaarEigenUnfolding.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c0.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemAdelicSchwartzSpaceOfLevelCompactSchwartz
import Definitions.hex_41.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzDoubleIntegralExistsStatement
import Definitions.hex_53.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseAStatement
import Definitions.hex_88.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseATwoStatement
import Definitions.hex_32.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StabilizerHaarLocalFactorCaseAThree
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
open scoped Classical
noncomputable section
namespace GlobalTheory.ConeSlices
end GlobalTheory.ConeSlices


