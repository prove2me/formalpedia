-- Prove2me | Definitions.hex_f3.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLagrangianVecMulVecCoords
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelLagrangianVecMulVecCoords
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T22:58:54.512218+00:00
-- url     : https://prove2.me/theorems/f35ab232-3040-5151-ac6f-5109d24f10c6
-- title:
--   Siegel Lagrangian Vec Mul Vec Coords
-- statement:
--   Definitions and structural lemmas for Siegel Lagrangian Vec Mul Vec Coords, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SiegelLagrangianVecMulVecCoords.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9d.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AvgFormApply
import Definitions.hex_84.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SmulIncMLagP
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
namespace GlobalTheory.SiegelConv
end GlobalTheory.SiegelConv


