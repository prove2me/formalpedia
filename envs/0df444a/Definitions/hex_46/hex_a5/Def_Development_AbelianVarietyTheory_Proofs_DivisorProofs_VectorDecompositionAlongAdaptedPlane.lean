-- Prove2me | Definitions.hex_46.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorDecompositionAlongAdaptedPlane
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_VectorDecompositionAlongAdaptedPlane
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-05T21:16:16.391896+00:00
-- url     : https://prove2.me/theorems/46a50edd-b008-5128-a2aa-11610a304d73
-- title:
--   Vector Decomposition Along Adapted Plane
-- statement:
--   Definitions and structural lemmas for Vector Decomposition Along Adapted Plane, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VectorDecompositionAlongAdaptedPlane.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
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
namespace GlobalTheory.Decomp
end GlobalTheory.Decomp


