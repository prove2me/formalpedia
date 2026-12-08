-- Prove2me | Definitions.hex_3c.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenUnfolding
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalEigenUnfolding
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-08T00:50:05.033334+00:00
-- url     : https://prove2.me/theorems/3c4284ee-c018-5149-9b9b-fca0dcfca723
-- title:
--   Config BLocal Eigen Unfolding
-- statement:
--   Definitions and structural lemmas for Config BLocal Eigen Unfolding, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalEigenUnfolding.lean

import Mathlib
import Definitions.hex_92.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocOpInfMul
import Definitions.hex_92.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalWeilOperatorContinuousStatement
import Definitions.hex_7b.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartTripleStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
open scoped Classical
namespace GlobalTheory.ThK.InfB
end GlobalTheory.ThK.InfB
end


