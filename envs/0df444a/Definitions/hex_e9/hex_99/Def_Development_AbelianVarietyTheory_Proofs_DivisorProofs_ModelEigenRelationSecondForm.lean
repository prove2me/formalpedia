-- Prove2me | Definitions.hex_e9.hex_99.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEigenRelationSecondForm
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEigenRelationSecondForm
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T10:32:16.807326+00:00
-- url     : https://prove2.me/theorems/e99935f7-6516-5f28-837b-ae62c03d00fe
-- title:
--   Model Eigen Relation Second Form
-- statement:
--   Definitions and structural lemmas for Model Eigen Relation Second Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelEigenRelationSecondForm.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ee.hex_47.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFiniteApproximationStatement
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvaluationMapIntertwinesStatement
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
namespace GlobalTheory.IsoXDecay
end GlobalTheory.IsoXDecay


