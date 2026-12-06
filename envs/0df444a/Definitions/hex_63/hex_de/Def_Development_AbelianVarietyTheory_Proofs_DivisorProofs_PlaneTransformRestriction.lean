-- Prove2me | Definitions.hex_63.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRestriction
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRestriction
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T00:29:27.040501+00:00
-- url     : https://prove2.me/theorems/63dec9ee-f57c-53bc-b170-f1be0205689f
-- title:
--   Plane Transform Restriction
-- statement:
--   Definitions and structural lemmas for Plane Transform Restriction, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRestriction.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_90.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VacGlueIndicator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.PlaneCo
namespace GlobalTheory.ThK.PlaneCo.BlockRead
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ThK.PlaneCo.BlockRead
namespace GlobalTheory.ThK.PlaneCo.BlockRead
end GlobalTheory.ThK.PlaneCo.BlockRead


