-- Prove2me | Definitions.hex_7a.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAReal
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAReal
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T13:23:54.199812+00:00
-- url     : https://prove2.me/theorems/7ab54486-827d-52bc-8af8-ff8dca06f4ef
-- title:
--   H1 Split Config AReal
-- statement:
--   Definitions and structural lemmas for H1 Split Config AReal, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/H1SplitConfigAReal.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_41.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IndLineInf
import Definitions.hex_5d.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolEqISupFockDeg
import Definitions.hex_eb.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_H1SplitConfigAGaussianStatement
import Definitions.hex_9a.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAInductionThetaLiftStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IndLine
end GlobalTheory.IndLine


