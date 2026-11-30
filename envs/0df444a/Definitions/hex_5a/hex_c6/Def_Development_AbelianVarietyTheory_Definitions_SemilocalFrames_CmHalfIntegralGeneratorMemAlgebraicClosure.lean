-- Prove2me | Definitions.hex_5a.hex_c6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
-- name    : Development_AbelianVarietyTheory_Definitions_SemilocalFrames_CmHalfIntegralGeneratorMemAlgebraicClosure
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T04:17:14.060631+00:00
-- url     : https://prove2.me/theorems/5ac6204d-e103-4706-9e41-233cca374109
-- title:
--   Cm Half Integral Generator Mem Algebraic Closure
-- statement:
--   Definitions and structural lemmas for Cm Half Integral Generator Mem Algebraic Closure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/SemilocalFrames/CmHalfIntegralGeneratorMemAlgebraicClosure.lean

import Mathlib
import Definitions.hex_65.hex_8a.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_UpperOff
import Definitions.hex_02.hex_f5.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_HeisenbergLeviConjugationMeasure
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf
open scoped InnerProductSpace ENNReal
namespace GlobalTheory.Amp.Model
def sw : Mat 2 1 := (!![0,0,0,0,1; 0,1,0,0,0; 0,0,1,0,0; 0,0,0,1,0; 1,0,0,0,0] : Matrix (Fin 5) (Fin 5) ℂ)
def z0 : Fin (2 * 1 + 2 + 1) → ℂ := (![0,0,0,1,0] : Fin 5 → ℂ)
def z1 : Fin (2 * 1 + 2 + 1) → ℂ := (![0,0,1,2,0] : Fin 5 → ℂ)
def xx : Mat 2 1 := (!![1,-1,0,0,-1/2; 0,1,0,0,1; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,1] : Matrix (Fin 5) (Fin 5) ℂ)
def xi : Mat 2 1 := (!![1,1,0,0,-1/2; 0,1,0,0,-1; 0,0,1,0,0; 0,0,0,1,0; 0,0,0,0,1] : Matrix (Fin 5) (Fin 5) ℂ)
example {m : ℕ} (S : Set (Matrix (Fin m) (Fin m) ℂ)) :
    (volume : Measure (lieE S)) = (stdOrthonormalBasis ℝ (lieE S)).toBasis.addHaar := rfl
end GlobalTheory.Amp.Model


