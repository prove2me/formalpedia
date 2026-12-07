-- Prove2me | Definitions.hex_96.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIwasawaMaximalParabolicFiniteReps
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicIwasawaMaximalParabolicFiniteReps
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-07T20:55:16.251174+00:00
-- url     : https://prove2.me/theorems/964e0287-9cde-57ea-8153-e748ff482367
-- title:
--   Adelic Iwasawa Maximal Parabolic Finite Reps
-- statement:
--   Definitions and structural lemmas for Adelic Iwasawa Maximal Parabolic Finite Reps, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AdelicIwasawaMaximalParabolicFiniteReps.lean

import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_c1.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AdelicGLIwasawaDecompositionStandardParabolic
import Definitions.hex_9e.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IwasawaDecompositionFiniteAdelesGL
import Definitions.hex_91.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsCompactIntegralGLFiniteAdeles
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
namespace GlobalTheory.IwaParab
def projP (R : Type) [CommRing R] (a r : ℕ) : Matrix (Fin a) (Fin a) R :=
  Matrix.diagonal fun i => if (i : ℕ) < r then 1 else 0
end GlobalTheory.IwaParab
namespace GlobalTheory.IwaParab
end GlobalTheory.IwaParab
namespace GlobalTheory.IwaParab
open scoped Pointwise
end GlobalTheory.IwaParab


