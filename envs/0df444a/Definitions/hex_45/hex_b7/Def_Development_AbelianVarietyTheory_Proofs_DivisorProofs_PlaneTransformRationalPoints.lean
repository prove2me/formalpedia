-- Prove2me | Definitions.hex_45.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRationalPoints
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlaneTransformRationalPoints
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T22:45:01.304194+00:00
-- url     : https://prove2.me/theorems/45b7661b-3e4a-5a89-9a12-27c9d8fdd736
-- title:
--   Plane Transform Rational Points
-- statement:
--   Definitions and structural lemmas for Plane Transform Rational Points, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PlaneTransformRationalPoints.lean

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
namespace GlobalTheory.ThK.PlaneCo.Rat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ThK.PlaneCo.Rat


