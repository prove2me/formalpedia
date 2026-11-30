-- Prove2me | Definitions.hex_f0.hex_79.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionPos
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T15:46:46.186766+00:00
-- url     : https://prove2.me/theorems/f0794bfc-19a1-4179-b90b-7616d277519a
-- title:
--   Matrix Tuple Distortion Pos
-- statement:
--   Definitions and structural lemmas for Matrix Tuple Distortion Pos, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/LiteratureResults/KTheoryStability/ReductionBoundsTorsion/HeightContinuity/MatrixTupleDistortionPos.lean

import Definitions.hex_85.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_ActLPos
import Definitions.hex_2a.hex_c6.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_HeightContinuity_MatrixTupleDistortionBoundOne
import Definitions.hex_ab.hex_21.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HermiteNormalForms_Detlow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix UpperTheory.V.KT Filter Topology
open scoped ComplexOrder
noncomputable section
namespace PositivityTheory.KB.HeightDistance
variable {L : Type} [Field L] [NumberField L] {N : ℕ}
def tv (B : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) (y : Lat L N) : ℝ :=
  ∑ w, nsq (B w *ᵥ toR y w)
def lm (B : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) : ℝ :=
  ⨅ y : {y : Lat L N // y ≠ 0}, tv B y.1
def hB (B : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ) : HS L N :=
  mkHS (fun w => (B w)ᴴ * B w) fun w => isHermitian_conjTranspose_mul_self (B w)
def iv (x : Gp L N) : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ :=
  fun w => (((x w)⁻¹ : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)
def tp (x : Gp L N) : InfinitePlace L → Matrix (Fin N) (Fin N) ℂ :=
  fun w => ((x w : GL (Fin N) ℂ) : Matrix (Fin N) (Fin N) ℂ)ᵀ
end PositivityTheory.KB.HeightDistance


