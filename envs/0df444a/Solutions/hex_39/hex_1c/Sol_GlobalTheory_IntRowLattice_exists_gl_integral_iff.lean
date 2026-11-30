-- Prove2me | solution 1 for GlobalTheory.IntRowLattice.exists_gl_integral_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T11:51:06.168103+00:00
-- url     : https://prove2.me/submissions/cd43468c-9735-4e11-960e-3d07f419e96e

import Mathlib
import Definitions.hex_7d.hex_35.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MatrixMeasurableSpace
import Definitions.hex_0d.hex_3b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_T2SpaceGeneralLinearGroup
import Definitions.hex_3b.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralCombinationGlNormalForm
import Theorems.hex_6c.hex_04.Thm_GlobalTheory_IntRowLattice_rowLat_isLattice
import Theorems.hex_cd.hex_53.Thm_GlobalTheory_IntRowLattice_exists_iff_rows
import Theorems.hex_b0.hex_3a.Thm_GlobalTheory_IntRowLattice_mem_iff_repr
import Theorems.hex_86.hex_aa.Thm_GlobalTheory_IntRowLattice_mul_toMatrix_apply

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.IntRowLattice
namespace GlobalTheory.IntRowLattice
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (n d : ℕ) (X : Matrix (Fin n) (Fin d) k) (c : k), c ≠ 0 →
    ∃ h : GL (Fin d) k, ∀ Y : Matrix (Fin n) (Fin d) k,
      (∃ (A : Matrix (Fin n) (Fin n) k) (B : Matrix (Fin n) (Fin d) k), (∀ i j, A i j ∈ 𝒪[k]) ∧ (∀ i j, B i j ∈ 𝒪[k]) ∧ Y = A * X + c • B) ↔
        ∀ i j, (Y * (h : Matrix (Fin d) (Fin d) k)) i j ∈ 𝒪[k] := by
  intro k _ _ _ _ n d X c hc
  haveI := rowLat_isLattice X c hc
  haveI : Module.Free 𝒪[k] (rowLat X c) := Submodule.IsLattice.free k _
  have hr : Module.finrank 𝒪[k] (rowLat X c) = d := by
    rw [Submodule.IsLattice.finrank_of_pi k (rowLat X c), Fintype.card_fin]
  let b := Module.finBasisOfFinrankEq 𝒪[k] (rowLat X c) hr
  let bK := b.extendOfIsLattice k
  let e := Pi.basisFun k (Fin d)
  let h : GL (Fin d) k := ⟨(bK.toMatrix e)ᵀ, (e.toMatrix bK)ᵀ,
    by rw [← Matrix.transpose_mul, e.toMatrix_mul_toMatrix_flip, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, bK.toMatrix_mul_toMatrix_flip, Matrix.transpose_one]⟩
  refine ⟨h, fun Y => ?_⟩
  rw [exists_iff_rows]
  have key : ∀ i j, (Y * (h : Matrix (Fin d) (Fin d) k)) i j = bK.repr (Y i) j :=
    fun i j => mul_toMatrix_apply bK Y i j
  simp only [key]
  exact forall_congr' fun i => mem_iff_repr (rowLat X c) b (Y i)
end GlobalTheory.IntRowLattice
