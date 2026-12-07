-- Prove2me | Definitions.hex_af.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionLocalFactor
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SeesawPairRestrictionLocalFactor
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T09:11:39.103081+00:00
-- url     : https://prove2.me/theorems/af4c5fa2-e968-5af6-9453-eccc64ea4263
-- title:
--   Seesaw Pair Restriction Local Factor
-- statement:
--   Definitions and structural lemmas for Seesaw Pair Restriction Local Factor, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SeesawPairRestrictionLocalFactor.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ea.hex_96.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLinApply
import Definitions.hex_f5.hex_0f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlanePairRestrictionFirst
import Definitions.hex_ac.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzConjMem
import Definitions.hex_f3.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConjLocalOperator
import Definitions.hex_e7.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerTransitive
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.DblEval
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.MixWOneDbl
end GlobalTheory.MixWOneDbl
end


