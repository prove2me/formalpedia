-- Prove2me | Definitions.hex_b2.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesAdmissible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModelEvaluationPreservesAdmissible
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T22:39:20.84319+00:00
-- url     : https://prove2.me/theorems/b22592f5-54dd-51f2-b596-95bce9c9c569
-- title:
--   Model Evaluation Preserves Admissible
-- statement:
--   Definitions and structural lemmas for Model Evaluation Preserves Admissible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ModelEvaluationPreservesAdmissible.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_ed.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsUSplittingTrRep
import Definitions.hex_b2.hex_79.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalIntertwinerUniqueScalarStatement
import Definitions.hex_ad.hex_4f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchimedeanIntertwinerUniqueStatement
import Definitions.hex_4f.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenExtendsContinuousStatement
import Definitions.hex_18.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilEigenContinuousInverseStatement
import Definitions.hex_65.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrictedTensorSchwartzStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.WeilTr MeasureTheory
open scoped Matrix ENNReal
namespace GlobalTheory.ModelTrUnit
end GlobalTheory.ModelTrUnit


