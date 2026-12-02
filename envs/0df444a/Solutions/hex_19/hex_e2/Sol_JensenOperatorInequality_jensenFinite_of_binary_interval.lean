-- Prove2me | solution 1 for JensenOperatorInequality.jensenFinite_of_binary_interval
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:28.408921+00:00
-- url     : https://prove2.me/submissions/291ad446-6d33-456f-b7af-67e8d1e43656

import Definitions.hex_13.hex_9d.Def_Quantum_TraceInequality_UnitaryBlockMatrix
import Definitions.hex_92.hex_de.Def_Quantum_TraceInequality_LownerHeinzTheorem
import Definitions.hex_19.hex_0e.Def_Quantum_TraceInequality_LownerHeinz_Defs
import Definitions.hex_42.hex_c1.Def_Quantum_TraceInequality_Core
import Definitions.hex_67.hex_4b.Def_Quantum_TraceInequality_CompressionInequality_SpectralBounds
import Definitions.hex_b3.hex_b9.Def_Quantum_TraceInequality_CompressionInequality_RotatedBlockCompression
import Definitions.hex_8e.hex_79.Def_Quantum_TraceInequality_CompressionInequality_JuliaUnitary
import Definitions.hex_be.hex_4e.Def_Quantum_TraceInequality_CompressionInequality_DefectOperators
import Definitions.hex_19.hex_83.Def_Quantum_TraceInequality_CompressionInequality_ContractionInstances
import Definitions.hex_2a.hex_2b.Def_Quantum_TraceInequality_CompressionInequality_BlockMatrix
import Definitions.hex_77.hex_e7.Def_Quantum_TraceInequality_BlockDiagonal
import Definitions.hex_ce.hex_a2.Def_Quantum_TraceInequality_BasicTheorems
import Definitions.hex_94.hex_4f.Def_Quantum_TraceInequality_Basic
import Definitions.hex_1d.hex_ed.Def_Quantum_QuantumMechanics_OperatorNotation
import Definitions.hex_47.hex_86.Def_Quantum_TraceInequality_JensenOperatorInequalityFinite
import Definitions.hex_70.hex_45.Def_Quantum_TraceInequality_JensenOperatorInequalityInterval
import Theorems.hex_4e.hex_b8.Thm_JensenOperatorInequality_finite_compression_spectrum_subset
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_b2.hex_37.Thm_HansenPedersen_ConvexityCharacterization_unitaryConjStarAlgHom_apply
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_e5.hex_01.Thm_JensenOperatorInequality_blockDiagonal_eq_blockOp
import Theorems.hex_22.hex_d0.Thm_JensenOperatorInequality_blockDiagonal_le_blockDiagonal
import Theorems.hex_e1.hex_a5.Thm_JensenOperatorInequality_blockDiagonal_le_left
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_29.hex_c2.Thm_JensenOperatorInequality_blockDiagonal_selfAdjoint
import Theorems.hex_54.hex_d0.Thm_JensenOperatorInequality_blockOp_mul
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
import Theorems.hex_04.hex_47.Thm_JensenOperatorInequality_cfcR_blockDiagonal
import Theorems.hex_54.hex_38.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_one
import Theorems.hex_6f.hex_e8.Thm_JensenOperatorInequality_hsumProj_blockDiagonal_zero
import Theorems.hex_0f.hex_a4.Thm_JensenOperatorInequality_hsumProj_blockOp_one
import Theorems.hex_2d.hex_22.Thm_JensenOperatorInequality_hsumProj_blockOp_zero
import Theorems.hex_54.hex_75.Thm_LownerHeinzCore_OperatorAntitoneOn_mono
import Theorems.hex_9a.hex_97.Thm_LownerHeinzCore_OperatorConcaveOn_mono
import Theorems.hex_c1.hex_04.Thm_LownerHeinzCore_OperatorConvexOn_mono
import Theorems.hex_6f.hex_91.Thm_LownerHeinzCore_OperatorMonotoneOn_mono
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_apply
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_one
attribute [local simp] HansenPedersen.ConvexityCharacterization.blockCLM_zero_zero
attribute [local simp] HansenPedersen.ConvexityCharacterization.unitaryConjStarAlgHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonalHom_apply
attribute [local simp] JensenOperatorInequality.blockDiagonal_one
attribute [local simp] JensenOperatorInequality.blockOp_star
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockDiagonal_zero
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_one
attribute [local simp] JensenOperatorInequality.hsumProj_blockOp_zero


section
namespace JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
namespace IntervalCompression
open HansenPedersen hiding cfcR
open HansenPedersen.ConvexityCharacterization
open scoped HansenPedersen.ConvexityCharacterization.ContractionInstances
end IntervalCompression
omit [Nontrivial ℋ] in
private lemma interval_block_compression (A B X Y : ℋ →L[ℂ] ℋ) :
    star (blockOp X 0 Y 0) * blockDiagonal A B * blockOp X 0 Y 0 =
      blockDiagonal (star X * A * X + star Y * B * Y) 0 := by
  rw [blockOp_star, blockDiagonal_eq_blockOp, blockOp_mul, blockOp_mul,
    blockDiagonal_eq_blockOp]
  congr 1 <;> simp [mul_assoc]
omit [Nontrivial ℋ] in
private lemma interval_block_gram (X Y : ℋ →L[ℂ] ℋ) :
    star (blockOp X 0 Y 0) * blockOp X 0 Y 0 =
      blockDiagonal (star X * X + star Y * Y) 0 := by
  have hone : blockDiagonal (1 : ℋ →L[ℂ] ℋ) 1 = 1 :=
    map_one (blockDiagonalHom (ℋ := ℋ))
  simpa [hone] using interval_block_compression (1 : ℋ →L[ℂ] ℋ) 1 X Y
omit [Nontrivial ℋ] in
private lemma interval_block_add (A B : ℋ →L[ℂ] ℋ) :
    blockDiagonal A 0 + blockDiagonal B 0 = blockDiagonal (A + B) 0 := by
  simpa only [blockDiagonalHom_apply, Prod.fst_add, Prod.snd_add, add_zero] using
    (map_add (blockDiagonalHom (ℋ := ℋ)) (A, 0) (B, 0)).symm
omit [Nontrivial ℋ] in
private lemma interval_block_sum {ι : Type v} [Fintype ι] (A : ι → ℋ →L[ℂ] ℋ) :
    ∑ i, blockDiagonal (A i) 0 = blockDiagonal (∑ i, A i) 0 := by
  simpa only [blockDiagonalHom_apply, Prod.fst_sum, Prod.snd_sum,
    Finset.sum_const_zero] using (map_sum (blockDiagonalHom (ℋ := ℋ))
    (fun i ↦ (A i, (0 : ℋ →L[ℂ] ℋ))) Finset.univ).symm
omit [Nontrivial ℋ] in
private lemma interval_zero_spectrum {I : Set ℝ} (h0 : 0 ∈ I) :
    spectrum ℝ (0 : ℋ →L[ℂ] ℋ) ⊆ I := by
  simpa using (CFC.spectrum_algebraMap_subset (A := ℋ →L[ℂ] ℋ) (0 : ℝ)).trans
    (Set.singleton_subset_iff.mpr h0)
omit [Nontrivial ℋ] in
private lemma interval_block_spectrum {I : Set ℝ} {A B : ℋ →L[ℂ] ℋ}
    (hA : spectrum ℝ A ⊆ I) (hB : spectrum ℝ B ⊆ I) :
    spectrum ℝ (blockDiagonal A B) ⊆ I := by
  exact (AlgHom.spectrum_apply_subset (blockDiagonalHom (ℋ := ℋ)) (A, B)).trans
    (by simpa only [Prod.spectrum_eq] using Set.union_subset hA hB)
private lemma jensen_fin_of_binary_interval {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (hc : ContinuousOn f I) (hf0 : f 0 ≤ 0)
    (hb : IntervalBinaryConditionAll.{u} I f) (n : ℕ) :
    ∀ {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K]
      [CompleteSpace K] [Nontrivial K] (A X : Fin n → K →L[ℂ] K),
      (∀ i, IsSelfAdjoint (A i)) → (∀ i, spectrum ℝ (A i) ⊆ I) →
      (∑ i, star (X i) * X i ≤ 1) →
      cfcR f (∑ i, star (X i) * A i * X i) ≤
        ∑ i, star (X i) * cfcR f (A i) * X i := by
  induction n using Nat.twoStepInduction with
  | zero =>
      intro K _ _ _ _ A X _ _ _
      simp only [Fin.sum_univ_zero]
      simpa [cfcR, Algebra.algebraMap_eq_smul_one] using
        smul_nonpos_of_nonpos_of_nonneg hf0 (show (0 : K →L[ℂ] K) ≤ 1 from zero_le_one)
  | one =>
      intro K _ _ _ _ A X hA hAs hX
      simpa using (hb (K := K) (A 0) 0 (X 0) 0 (hA 0) (by simp)
        (hAs 0) (interval_zero_spectrum h0) (by simpa using hX))
  | more n _ ih =>
      intro K _ _ _ _ A X hA hAs hX
      let P : Fin (n + 1) → HSum K →L[ℂ] HSum K :=
        Fin.cons (blockDiagonal (A 0) (A 1))
          (fun i ↦ blockDiagonal (A i.succ.succ) 0)
      let V : Fin (n + 1) → HSum K →L[ℂ] HSum K :=
        Fin.cons (blockOp (X 0) 0 (X 1) 0)
          (fun i ↦ blockOp (X i.succ.succ) 0 0 0)
      have hP : ∀ i, IsSelfAdjoint (P i) := by
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact blockDiagonal_selfAdjoint (hA 0) (hA 1)
        · exact blockDiagonal_selfAdjoint (hA j.succ.succ) (by simp)
      have hPs : ∀ i, spectrum ℝ (P i) ⊆ I := by
        intro i
        refine Fin.cases ?_ (fun j ↦ ?_) i
        · exact interval_block_spectrum (hAs 0) (hAs 1)
        · exact interval_block_spectrum (hAs j.succ.succ) (interval_zero_spectrum h0)
      have hgram : ∑ i, star (V i) * V i =
          blockDiagonal (∑ i, star (X i) * X i) 0 := by
        simp only [Fin.sum_univ_succ, V, Fin.cons_zero, Fin.cons_succ,
          interval_block_gram, star_zero, mul_zero, add_zero]
        rw [interval_block_sum, interval_block_add]
        congr 1
        simp only [add_assoc, Fin.succ_zero_eq_one]
      have hV : ∑ i, star (V i) * V i ≤ 1 := by
        rw [hgram]
        have hone : blockDiagonal (1 : K →L[ℂ] K) 1 = 1 :=
          map_one (blockDiagonalHom (ℋ := K))
        rw [← hone]
        exact blockDiagonal_le_blockDiagonal hX zero_le_one
      have hcompress : ∑ i, star (V i) * P i * V i =
          blockDiagonal (∑ i, star (X i) * A i * X i) 0 := by
        simp only [Fin.sum_univ_succ, P, V, Fin.cons_zero, Fin.cons_succ,
          interval_block_compression, star_zero, mul_zero, add_zero]
        rw [interval_block_sum, interval_block_add]
        congr 1
        simp only [add_assoc, Fin.succ_zero_eq_one]
      have hcfc (C D : K →L[ℂ] K) (hC : IsSelfAdjoint C) (hD : IsSelfAdjoint D)
          (hCs : spectrum ℝ C ⊆ I) (hDs : spectrum ℝ D ⊆ I) :
          cfcR f (blockDiagonal C D) = blockDiagonal (cfcR f C) (cfcR f D) :=
        cfcR_blockDiagonal f C D hC hD (hc.mono (Set.union_subset hCs hDs))
      have hright : ∑ i, star (V i) * cfcR f (P i) * V i =
          blockDiagonal (∑ i, star (X i) * cfcR f (A i) * X i) 0 := by
        simp only [Fin.sum_univ_succ, P, V, Fin.cons_zero, Fin.cons_succ]
        rw [hcfc _ _ (hA 0) (hA 1) (hAs 0) (hAs 1), interval_block_compression]
        simp_rw [hcfc _ _ (hA _) (by simp) (hAs _) (interval_zero_spectrum h0),
          interval_block_compression]
        simp only [star_zero, zero_mul, mul_zero, add_zero]
        rw [interval_block_sum, interval_block_add]
        congr 1
        simp only [add_assoc, Fin.succ_zero_eq_one]
      have hsum := finite_compression_spectrum_subset hI h0 A X hA hAs hX
      have h := ih P V hP hPs hV
      rw [hcompress, hright,
        hcfc _ _ hsum.1 (by simp) hsum.2 (interval_zero_spectrum h0)] at h
      exact blockDiagonal_le_left h
end JensenOperatorInequality
end

set_option autoImplicit true
open JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_501
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_502
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_503
attribute [local instance] JensenOperatorInequality._p2m_local_instance_e7a0c7bc55_504
namespace JensenOperatorInequality
theorem _root_.solution {ι : Type v} [Fintype ι]
    {I : Set ℝ} {f : ℝ → ℝ} (hI : I.OrdConnected) (h0 : 0 ∈ I)
    (hc : ContinuousOn f I) (hf0 : f 0 ≤ 0) (hb : IntervalBinaryConditionAll.{u} I f)
    (A X : ι → ℋ →L[ℂ] ℋ) (hA : ∀ i, IsSelfAdjoint (A i))
    (hAs : ∀ i, spectrum ℝ (A i) ⊆ I) (hX : ∑ i, star (X i) * X i ≤ 1) :
    cfcR f (∑ i, star (X i) * A i * X i) ≤
      ∑ i, star (X i) * cfcR f (A i) * X i := by
  classical
  let e := (Fintype.equivFin ι).symm
  have h := jensen_fin_of_binary_interval hI h0 hc hf0 (@hb) (Fintype.card ι)
    (fun i ↦ A (e i)) (fun i ↦ X (e i)) (fun i ↦ hA (e i)) (fun i ↦ hAs (e i))
    (by simpa only [e.sum_comp (fun i ↦ star (X i) * X i)] using hX)
  simpa only [e.sum_comp (fun i ↦ star (X i) * A i * X i),
    e.sum_comp (fun i ↦ star (X i) * cfcR f (A i) * X i)] using h
end JensenOperatorInequality
