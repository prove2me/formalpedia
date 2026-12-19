-- Prove2me | Definitions.hex_04.hex_13.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerRestrictionUnitary
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-18T12:46:09.423973+00:00
-- url     : https://prove2.me/theorems/04136998-9b77-5fc2-b74a-d557b22e244c
-- title:
--   Eigen Intertwiner Restriction Unitary
-- statement:
--   Definitions and structural lemmas for Eigen Intertwiner Restriction Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerRestrictionUnitary.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_dc.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUnipotentFundamentalDomain
import Definitions.hex_05.hex_37.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCentralUnipotentTranslateStatement
import Definitions.hex_8a.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapPairCompatStatement
import Definitions.hex_be.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EvalMapPairCompatAltBis
import Definitions.hex_8c.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharExistsNeOneStatement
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
namespace GlobalTheory.AnisConstTerm
end GlobalTheory.AnisConstTerm


