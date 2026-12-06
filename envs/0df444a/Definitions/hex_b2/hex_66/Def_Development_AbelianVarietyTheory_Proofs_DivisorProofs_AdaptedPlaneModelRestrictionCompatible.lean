-- Prove2me | Definitions.hex_b2.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneModelRestrictionCompatible
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdaptedPlaneModelRestrictionCompatible
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T22:45:13.910708+00:00
-- url     : https://prove2.me/theorems/b266e1af-607e-5ec1-9eb0-f8ab6f2f8b4a
-- title:
--   Adapted Plane Model Restriction Compatible
-- statement:
--   Definitions and structural lemmas for Adapted Plane Model Restriction Compatible, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdaptedPlaneModelRestrictionCompatible.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_38.hex_29.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormLeIncInf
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.ThK.EvAt0
noncomputable section
namespace GlobalTheory.ThK.EvAt0.Coef
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.ThK.EvAt0.Coef


