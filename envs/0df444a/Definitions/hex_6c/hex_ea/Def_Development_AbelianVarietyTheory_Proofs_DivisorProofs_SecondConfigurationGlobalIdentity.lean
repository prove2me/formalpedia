-- Prove2me | Definitions.hex_6c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationGlobalIdentity
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationGlobalIdentity
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-18T12:27:15.19737+00:00
-- url     : https://prove2.me/theorems/6ceacfc3-4a17-56b7-963f-078ec739a24a
-- title:
--   Second Configuration Global Identity
-- statement:
--   Definitions and structural lemmas for Second Configuration Global Identity, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SecondConfigurationGlobalIdentity.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_06.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_CmCharacterConjugateInverse
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqOfComponentTensorAdelicFunctionEq
import Definitions.hex_b5.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeviEvaluationConfigBTripleStatement
import Definitions.hex_90.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLeviTriplePairStatement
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
noncomputable section
namespace GlobalTheory.ConeVIntegrand
end GlobalTheory.ConeVIntegrand


