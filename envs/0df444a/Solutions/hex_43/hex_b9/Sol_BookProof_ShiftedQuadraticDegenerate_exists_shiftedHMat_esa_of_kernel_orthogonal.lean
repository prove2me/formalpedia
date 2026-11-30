-- Prove2me | solution 1 for BookProof.ShiftedQuadraticDegenerate.exists_shiftedHMat_esa_of_kernel_orthogonal
-- status  : ACCEPTED   (prove)
-- author  : @leonardopedro
-- created : 2026-10-11T09:33:40.859802+00:00
-- url     : https://prove2.me/submissions/fd533902-cd09-4149-a990-6ad2cee8d5b4

-- Generated from ChapterShiftedQuadraticDegenerate.lean — solution of BookProof.ShiftedQuadraticDegenerate.exists_shiftedHMat_esa_of_kernel_orthogonal
import Mathlib
import Definitions.hex_3a.hex_3f.Def_ChapterShiftedQuadraticDegenerate
import Theorems.hex_65.hex_f1.Thm_BookProof_ShiftedQuadraticDegenerate_exists_equilibrium
import Theorems.hex_85.hex_c8.Thm_BookProof_ShiftedQuadraticDegenerate_shiftedHMatOp_symmetric_of_equilibrium
import Theorems.hex_25.hex_37.Thm_BookProof_ShiftedQuadraticDegenerate_shiftedHMatOp_essentiallySelfAdjoint_of_equilibrium
import Theorems.hex_38.hex_a7.Thm_BookProof_ShiftedHermiteCore_polyGaussCoreT_dense
import Theorems.hex_eb.hex_79.Thm_BookProof_StoneBridge_exists_stone_flow_of_esa
import Definitions.hex_1b.hex_be.Def_ChapterHermiteProductBasis
import Definitions.hex_31.hex_3b.Def_ChapterHyperbolicQuadraticEsa
import Definitions.hex_a8.hex_0b.Def_ChapterQuadraticRotationEsa
import Definitions.hex_7c.hex_89.Def_ChapterShiftedQuadraticEsa
import Definitions.hex_23.hex_db.Def_ChapterShiftedQuadraticMatrixEsa
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_d9.hex_fb.Def_ChapterSirkTrotterKato
import Definitions.hex_33.hex_5e.Def_ChapterStoneEigenflow
import Definitions.hex_48.hex_6e.Def_ChapterEsaClosureCore
import Definitions.hex_46.hex_6a.Def_ChapterFarisLavineCore
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_c6.hex_c6.Def_ChapterShiftedHermiteCore
import Definitions.hex_6d.hex_c3.Def_ChapterStoneBridge
import Definitions.hex_70.hex_62.Def_ChapterStoneResolvent
open BookProof.ShiftedQuadraticDegenerate




open MeasureTheory MvPolynomial Matrix
open BookProof.HermiteProductCore BookProof.HermiteProductBasis
open BookProof.HyperbolicQuadratic
open BookProof.QuadraticRotation
open BookProof.ShiftedHermiteCore
open BookProof.ShiftedQuadratic
open BookProof.ShiftedQuadraticMatrix
open BookProof.FarisLavine
open BookProof.StoneBridge BookProof.EsaClosure BookProof.ChapterStoneResolvent
open BookProof.StoneEigenflow

noncomputable section

variable {d : ℕ}

variable {d : ℕ}

set_option maxHeartbeats 1000000 in
theorem solution {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (b b' : Fin d → ℝ)
    (hb : ∀ v : Fin d → ℝ, (∀ i, ∑ j, A i j * v j = 0) → ∑ i, b i * v i = 0)
    (hb' : ∀ v : Fin d → ℝ, (∀ i, ∑ j, A i j * v j = 0) → ∑ i, b' i * v i = 0) :
    ∃ a k : Vd d,
      Dense ((polyGaussCoreT a k : Submodule ℂ (L2d d)) : Set (L2d d)) ∧
      SymmetricOn (polyGaussCoreT a k) (shiftedHMatOp a k A b b') ∧
      EssentiallySelfAdjointOn (polyGaussCoreT a k) (shiftedHMatOp a k A b b') ∧
      ∃ (T : UnboundedSelfAdjoint (L2d d)) (U : ℝ → (L2d d →L[ℂ] L2d d)),
        IsSelfAdjointExtension (shiftedHMatOp a k A b b') T.op ∧ IsStoneFlow T U := by

  obtain ⟨a0, ha0⟩ := exists_equilibrium hA (w := fun i => -2 * b i) (by
    intro v hv
    have := hb v hv
    calc ∑ i, (-2 * b i) * v i = -2 * ∑ i, b i * v i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero])
  obtain ⟨k0, hk0⟩ := exists_equilibrium hA (w := fun i => -(b' i) / 2) (by
    intro v hv
    have := hb' v hv
    calc ∑ i, (-(b' i) / 2) * v i = (-(1:ℝ)/2) * ∑ i, b' i * v i := by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by ring
      _ = 0 := by rw [this, mul_zero])
  refine ⟨(WithLp.toLp 2 a0 : Vd d), (WithLp.toLp 2 k0 : Vd d), polyGaussCoreT_dense _ _,
    shiftedHMatOp_symmetric_of_equilibrium hA b b' _ _ ha0 hk0,
    shiftedHMatOp_essentiallySelfAdjoint_of_equilibrium hA b b' _ _ ha0 hk0, ?_⟩
  exact exists_stone_flow_of_esa _ (polyGaussCoreT_dense _ _)
    (shiftedHMatOp_symmetric_of_equilibrium hA b b' _ _ ha0 hk0)
    (shiftedHMatOp_essentiallySelfAdjoint_of_equilibrium hA b b' _ _ ha0 hk0)
