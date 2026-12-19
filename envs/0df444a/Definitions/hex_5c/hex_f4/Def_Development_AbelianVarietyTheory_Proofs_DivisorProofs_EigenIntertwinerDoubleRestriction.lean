-- Prove2me | Definitions.hex_5c.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerDoubleRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerDoubleRestriction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-18T14:27:29.074515+00:00
-- url     : https://prove2.me/theorems/5cf46b56-5581-5892-90a2-4841114afb6e
-- title:
--   Eigen Intertwiner Double Restriction
-- statement:
--   Definitions and structural lemmas for Eigen Intertwiner Double Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenIntertwinerDoubleRestriction.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_3c.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationEquivariantStatement
import Definitions.hex_15.hex_45.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationSeesawStatement
import Definitions.hex_14.hex_93.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationRestrictionStatement
import Definitions.hex_ed.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationNonvanishingStatement
import Definitions.hex_5e.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationInductionStatement
import Definitions.hex_18.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedEvaluationCompatibleLeviStatement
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
namespace GlobalTheory.ThKIso
end GlobalTheory.ThKIso


