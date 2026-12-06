-- Prove2me | Definitions.hex_39.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerLeviDecomposition
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentStabilizerLeviDecomposition
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:39:25.707187+00:00
-- url     : https://prove2.me/theorems/395dd0f8-0a2c-5483-85b3-fa26cc351f56
-- title:
--   Unipotent Stabilizer Levi Decomposition
-- statement:
--   Definitions and structural lemmas for Unipotent Stabilizer Levi Decomposition, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnipotentStabilizerLeviDecomposition.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_a4.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrameDualGram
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
namespace GlobalTheory.PlaneProj
open Matrix
variable {A : Type} [CommRing A] {m n k : Type} [Fintype m] [Fintype n] [Fintype k]
end GlobalTheory.PlaneProj
namespace GlobalTheory.PlaneProj
open Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.PlaneProj


