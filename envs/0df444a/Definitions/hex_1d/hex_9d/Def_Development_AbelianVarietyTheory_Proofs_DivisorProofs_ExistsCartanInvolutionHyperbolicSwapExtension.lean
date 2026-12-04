-- Prove2me | Definitions.hex_1d.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionHyperbolicSwapExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCartanInvolutionHyperbolicSwapExtension
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T10:19:32.560793+00:00
-- url     : https://prove2.me/theorems/1d9dcf3d-4ca7-573d-bb77-3c44500fdd25
-- title:
--   Exists Cartan Involution Hyperbolic Swap Extension
-- statement:
--   Definitions and structural lemmas for Exists Cartan Involution Hyperbolic Swap Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCartanInvolutionHyperbolicSwapExtension.lean

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_0c.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemLowLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix nonZeroDivisors
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.PlaneSkew
namespace GlobalTheory.PlaneCartan
open Matrix
end GlobalTheory.PlaneCartan
namespace GlobalTheory.PlaneCartan
open Matrix
def swapI : Matrix (Fin 2) (Fin 2) ℂ := !![0, -Complex.I; Complex.I, 0]
def hypI : Matrix (Fin 2) (Fin 2) ℂ := !![0, Complex.I; -Complex.I, 0]
end GlobalTheory.PlaneCartan
namespace GlobalTheory.PlaneCartan
open Matrix
noncomputable def cols {n₁ : ℕ} (X Y : Fin (n₁ + 2) → ℂ) (ι : Matrix (Fin (n₁ + 2)) (Fin n₁) ℂ) :
    Matrix (Fin (n₁ + 2)) (Fin n₁ ⊕ Fin 2) ℂ :=
  Matrix.fromCols ι (Matrix.of fun i k => (![X, Y] k) i)
end GlobalTheory.PlaneCartan
namespace GlobalTheory.PlaneCartan
open Matrix
end GlobalTheory.PlaneCartan


