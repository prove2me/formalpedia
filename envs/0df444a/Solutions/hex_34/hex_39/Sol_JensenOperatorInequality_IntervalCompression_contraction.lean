-- Prove2me | solution 1 for JensenOperatorInequality.IntervalCompression.contraction
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T23:03:28.031162+00:00
-- url     : https://prove2.me/submissions/814bc798-d8ff-4864-b5cd-b8d70e66efc5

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
import Theorems.hex_eb.hex_24.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_add
import Theorems.hex_ac.hex_10.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_apply
import Theorems.hex_be.hex_fd.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_mul
import Theorems.hex_fb.hex_14.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_one
import Theorems.hex_dd.hex_a6.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_star
import Theorems.hex_72.hex_bf.Thm_HansenPedersen_ConvexityCharacterization_blockCLM_zero_zero
import Theorems.hex_03.hex_e4.Thm_HansenPedersen_ConvexityCharacterization_defectLeft_norm_le_one
import Theorems.hex_64.hex_57.Thm_HansenPedersen_ConvexityCharacterization_defectLeft_selfAdjoint
import Theorems.hex_4c.hex_0f.Thm_HansenPedersen_ConvexityCharacterization_defectRight_selfAdjoint
import Theorems.hex_18.hex_28.Thm_HansenPedersen_ConvexityCharacterization_diagMapCLM_fst_le_of_le
import Theorems.hex_4b.hex_57.Thm_HansenPedersen_ConvexityCharacterization_julia_block_mem_unitary
import Theorems.hex_62.hex_3c.Thm_HansenPedersen_ConvexityCharacterization_signFlip_block_mem_unitary
import Theorems.hex_47.hex_a8.Thm_HansenPedersen_ConvexityCharacterization_smul_blockCLM
import Theorems.hex_85.hex_7c.Thm_HansenPedersen_ConvexityCharacterization_star_mul_selfAdjoint_mul
import Theorems.hex_9f.hex_48.Thm_HansenPedersen_ConvexityCharacterization_star_mul_self_le_one_of_norm_le_one
import Theorems.hex_b2.hex_37.Thm_HansenPedersen_ConvexityCharacterization_unitaryConjStarAlgHom_apply
import Theorems.hex_8a.hex_8c.Thm_HansenPedersen_Internal_isSelfAdjoint_diagMapCLM
import Theorems.hex_2b.hex_13.Thm_HansenPedersen_cfcR_diagMapCLM_union
import Theorems.hex_a9.hex_60.Thm_HansenPedersen_isSelfAdjoint_cfcR
import Theorems.hex_94.hex_0a.Thm_HansenPedersen_nontrivial_of_nontrivial_L
import Theorems.hex_29.hex_88.Thm_JensenOperatorInequality_blockDiagonalHom_apply
import Theorems.hex_b4.hex_68.Thm_JensenOperatorInequality_blockDiagonal_one
import Theorems.hex_86.hex_d3.Thm_JensenOperatorInequality_blockOp_star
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
private lemma zero_spectrum {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {I : Set ℝ} (h0 : 0 ∈ I) :
    spectrum ℝ (0 : L K) ⊆ I := by
  simpa using (CFC.spectrum_algebraMap_subset (A := L K) (0 : ℝ)).trans
    (Set.singleton_subset_iff.mpr h0)
private lemma diag_spectrum {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {I : Set ℝ} {A B : L K}
    (_hA : IsSelfAdjoint A) (_hB : IsSelfAdjoint B)
    (hA : spectrum ℝ A ⊆ I) (hB : spectrum ℝ B ⊆ I) :
    spectrum ℝ (HansenPedersen.Internal.diagMapCLM A B) ⊆ I := by
  have h := AlgHom.spectrum_apply_subset
    ((HansenPedersen.Internal.diagStarAlgHom (K := K) (L' := K)).restrictScalars ℝ) (A, B)
  exact h.trans (by simpa only [Prod.spectrum_eq] using Set.union_subset hA hB)
private lemma compression_spectrum {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {I : Set ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) {A C : L K}
    (hA : IsSelfAdjoint A) (hAs : spectrum ℝ A ⊆ I) (hC : ‖C‖ ≤ 1) :
    spectrum ℝ (star C * A * C) ⊆ I := by
  simpa using (finite_compression_spectrum_subset (ι := Fin 1) hI h0
    (fun _ ↦ A) (fun _ ↦ C) (fun _ ↦ hA) (fun _ ↦ hAs)
    (by simpa using star_mul_self_le_one_of_norm_le_one hC)).2
private lemma diag_cfc {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {I : Set ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f I) {A B : L K} (hA : IsSelfAdjoint A) (hB : IsSelfAdjoint B)
    (hAs : spectrum ℝ A ⊆ I) (hBs : spectrum ℝ B ⊆ I) :
    cfcR f (HansenPedersen.Internal.diagMapCLM A B) =
      HansenPedersen.Internal.diagMapCLM (cfcR f A) (cfcR f B) :=
  HansenPedersen.cfcR_diagMapCLM_union (hc.mono (Set.union_subset hAs hBs)) hA hB
private lemma unitary_cfc {K : Type u} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {I : Set ℝ} {f : ℝ → ℝ}
    (hc : ContinuousOn f I) {A : L K} (hA : IsSelfAdjoint A)
    (hAs : spectrum ℝ A ⊆ I) (U : unitary (L K)) :
    cfcR f (star (↑U : L K) * A * (↑U : L K)) =
      star (↑U : L K) * cfcR f A * (↑U : L K) := by
  let φ : L K →⋆ₐ[ℝ] L K := Unitary.conjStarAlgAut ℝ (L K) (star U)
  have hφ : Continuous φ := by
    have hc : Continuous (fun T : L K ↦ star (↑U : L K) * T * (↑U : L K)) := by
      fun_prop
    have heq : (fun T : L K ↦ φ T) =
        (fun T : L K ↦ star (↑U : L K) * T * (↑U : L K)) := by
      funext T
      simp [φ, Unitary.conjStarAlgAut_apply, mul_assoc]
    simpa only [heq] using hc
  have hm := StarAlgHom.map_cfc (φ := φ) (f := f) (a := A)
    (hf := hc.mono hAs) (hφ := hφ) (ha := hA) (hφa := hA.map φ)
  simpa [φ, cfcR, Unitary.conjStarAlgAut_apply, mul_assoc] using hm.symm
private lemma star_juliaBlock_mul_diag_mul_juliaBlock
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (C E D W Z : L K) (hE : star E = E) (hD : star D = D) :
    star (blockCLM C (-E) D (star C)) * blockCLM W 0 0 Z * blockCLM C (-E) D (star C) =
      blockCLM (star C * W * C + D * Z * D)
        (-(star C * W * E) + D * Z * star C)
        (-(E * W * C) + C * Z * D)
        (E * W * E + C * Z * star C) := by
  rw [blockCLM_star, blockCLM_mul, blockCLM_mul]
  simp [hE, hD, mul_assoc, add_comm]
private lemma star_signedJuliaBlock_mul_diag_mul_signedJuliaBlock
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (C E D W Z : L K) (hE : star E = E) (hD : star D = D) :
    star (blockCLM C E D (-(star C))) * blockCLM W 0 0 Z * blockCLM C E D (-(star C)) =
      blockCLM (star C * W * C + D * Z * D)
        (star C * W * E - D * Z * star C)
        (E * W * C - C * Z * D)
        (E * W * E + C * Z * star C) := by
  rw [blockCLM_star, blockCLM_mul, blockCLM_mul]
  simp [hE, hD, mul_assoc, sub_eq_add_neg, add_comm]
private lemma half_smul_add_blockCLM_of_neg
    {K : Type u} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (a b b' c c' d : L K) (hb : b' = -b) (hc : c' = -c) :
    (1 / 2 : ℝ) • (blockCLM a b' c' d + blockCLM a b c d) =
      HansenPedersen.Internal.diagMapCLM a d := by
  subst hb hc
  rw [blockCLM_add, smul_blockCLM]
  have ha2 : (1 / 2 : ℝ) • (a + a) = a := by
    rw [smul_add, ← add_smul]
    norm_num
  have hd2 : (1 / 2 : ℝ) • (d + d) = d := by
    rw [smul_add, ← add_smul]
    norm_num
  rw [neg_add_cancel, neg_add_cancel, smul_zero, ha2, hd2, blockCLM_zero_zero]
private lemma mul_cfcR_zero_mul {K : Type u}
    [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    [ContinuousFunctionalCalculus ℝ (L K) IsSelfAdjoint]
    (f : ℝ → ℝ) (D : L K) :
    D * cfcR (ℋ := K) f 0 * D = (f 0 : ℝ) • (D * D) := by
  simp [cfcR, Algebra.algebraMap_eq_smul_one]
end IntervalCompression
end JensenOperatorInequality
end

set_option autoImplicit true
open JensenOperatorInequality
open LownerHeinzTheorem
universe u v
variable {ℋ : Type u} [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ]
  [CompleteSpace ℋ] [Nontrivial ℋ]
open JensenOperatorInequality.IntervalCompression
open HansenPedersen hiding cfcR
open HansenPedersen.ConvexityCharacterization
open scoped HansenPedersen.ConvexityCharacterization.ContractionInstances
namespace JensenOperatorInequality.IntervalCompression
theorem _root_.solution {I : Set ℝ} {f : ℝ → ℝ}
    (hI : I.OrdConnected) (h0 : 0 ∈ I) (hf : ContinuousOn f I)
    (hop : OperatorConvexOnAll.{u} I f) (hf0 : f 0 ≤ 0)
    {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    [Nontrivial H] {A C : L H} (hA : IsSelfAdjoint A)
    (hσA : spectrum ℝ A ⊆ I) (hC : ‖C‖ ≤ 1) :
    cfcR f (star C * A * C) ≤ star C * cfcR f A * C := by
  letI : Algebra ℝ (L (WithLp 2 (H × H))) := inferInstance
  letI : NormedSpace ℝ (L (WithLp 2 (H × H))) := inferInstance
  letI : Module ℝ (L (WithLp 2 (H × H))) := inferInstance
  /- Step 1: Build the Julia dilation encoding the contraction as a midpoint problem. -/
  haveI : Nontrivial H := HansenPedersen.nontrivial_of_nontrivial_L
  haveI : Nontrivial (WithLp 2 (H × H)) := inferInstance
  let E : L H := defectLeft C
  let D : L H := defectRight C
  let A0 : L (WithLp 2 (H × H)) := HansenPedersen.Internal.diagMapCLM A 0
  let F0 : L (WithLp 2 (H × H)) :=
    HansenPedersen.Internal.diagMapCLM (cfcR (ℋ := H) f A) (cfcR (ℋ := H) f 0)
  let U0 : L (WithLp 2 (H × H)) := blockCLM C (-E) D (star C)
  let S0 : L (WithLp 2 (H × H)) := blockCLM (1 : L H) 0 0 (- (1 : L H))
  let U : unitary (L (WithLp 2 (H × H))) := ⟨U0, julia_block_mem_unitary (K := H) hC⟩
  let S : unitary (L (WithLp 2 (H × H))) := ⟨S0, signFlip_block_mem_unitary (K := H)⟩
  let V : unitary (L (WithLp 2 (H × H))) := U * S
  let X : L (WithLp 2 (H × H)) := star (↑U : L (WithLp 2 (H × H))) * A0 * (↑U : L _)
  let Y : L (WithLp 2 (H × H)) := star (↑V : L (WithLp 2 (H × H))) * A0 * (↑V : L _)
  let M : L H := star C * A * C
  let N : L H := E * A * E
  let R : L H := star C * cfcR (ℋ := H) f A * C + D * cfcR (ℋ := H) f 0 * D
  let T : L H := E * cfcR (ℋ := H) f A * E + C * cfcR (ℋ := H) f 0 * star C
  have hEstar : star E = E := (defectLeft_selfAdjoint (K := H) C).star_eq
  have hDstar : star D = D := (defectRight_selfAdjoint (K := H) C).star_eq
  have h0self : IsSelfAdjoint (0 : L H) := IsSelfAdjoint.zero _
  /- Step 2: Transfer self-adjointness and spectral control from A to the dilated conjugates. -/
  have hA0self : IsSelfAdjoint A0 := by
    simpa [A0] using HansenPedersen.Internal.isSelfAdjoint_diagMapCLM hA h0self
  have hσA0 : spectrum ℝ A0 ⊆ I := by
    simpa [A0] using diag_spectrum
      (K := H) hA h0self hσA (zero_spectrum h0)
  have hXself : IsSelfAdjoint X := by
    simpa [X, A0, U0, U] using hA0self.map (unitaryConjStarAlgHom U)
  have hYself : IsSelfAdjoint Y := by
    simpa [Y, A0, V] using hA0self.map (unitaryConjStarAlgHom V)
  have hσX : spectrum ℝ X ⊆ I := by
    have hspec : spectrum ℝ X = spectrum ℝ A0 := by
      dsimp [X]
      exact Unitary.spectrum_star_left_conjugate (R := ℝ) (a := A0) (U := U)
    rw [hspec]
    exact hσA0
  have hσY : spectrum ℝ Y ⊆ I := by
    have hspec : spectrum ℝ Y = spectrum ℝ A0 := by
      dsimp [Y]
      exact Unitary.spectrum_star_left_conjugate (R := ℝ) (a := A0) (U := V)
    rw [hspec]
    exact hσA0
  have hConv :
      HOperatorConvexOnInterval (WithLp 2 (H × H)) (I) f :=
    hop (K := WithLp 2 (H × H))
  have hA0block : A0 = blockCLM A 0 0 0 := by
    dsimp [A0]
    exact (blockCLM_zero_zero (K := H) A (0 : L H)).symm
  /- Step 3: Rewrite the conjugates so off-diagonal blocks cancel on averaging. -/
  have hXblock :
      X =
        blockCLM M (-(star C * A * E)) (-(E * A * C)) N := by
    dsimp only [X, U, U0]
    rw [show A0 = blockCLM A 0 0 0 by simpa [blockCLM_zero_zero] using hA0block]
    rw [star_juliaBlock_mul_diag_mul_juliaBlock (K := H) C E D A 0 hEstar hDstar]
    simp [M, N]
  have hVblock :
      (↑V : L (WithLp 2 (H × H))) = blockCLM C E D (- star C) := by
    dsimp [V, U, S, U0, S0]
    rw [blockCLM_mul]
    simp
  have hYblock :
      Y =
        blockCLM M (star C * A * E) (E * A * C) N := by
    dsimp only [Y]
    rw [hVblock]
    rw [show A0 = blockCLM A 0 0 0 by simpa [blockCLM_zero_zero] using hA0block]
    rw [star_signedJuliaBlock_mul_diag_mul_signedJuliaBlock (K := H) C E D A 0 hEstar hDstar]
    simp [M, N]
  have havg :
      (1 / 2 : ℝ) • (X + Y) = HansenPedersen.Internal.diagMapCLM M N := by
    rw [hXblock, hYblock]
    exact half_smul_add_blockCLM_of_neg M _ _ _ _ N rfl rfl
  have hσM : spectrum ℝ M ⊆ I := by
    simpa [M] using compression_spectrum hI h0 hA hσA hC
  have hσN : spectrum ℝ N ⊆ I := by
    have hEnorm : ‖E‖ ≤ 1 := defectLeft_norm_le_one (K := H) hC
    simpa [N, E, hEstar] using compression_spectrum hI h0 hA hσA hEnorm
  have hMself : IsSelfAdjoint M := by
    simpa [M] using star_mul_selfAdjoint_mul (K := H) (T := A) (C := C) hA
  have hNself : IsSelfAdjoint N := by
    simpa [N, E, hEstar] using star_mul_selfAdjoint_mul (K := H) (T := A) (C := E) hA
  /- Step 4: Identify the averaged CFC and the two conjugate CFCs in diagonal form. -/
  have hcfavg :
      cfcR (ℋ := WithLp 2 (H × H)) f ((1 / 2 : ℝ) • (X + Y)) =
        HansenPedersen.Internal.diagMapCLM (cfcR (ℋ := H) f M) (cfcR (ℋ := H) f N) := by
    rw [havg]
    simpa using diag_cfc (K := H) hf hMself hNself hσM hσN
  have hcfA0 :
      cfcR (ℋ := WithLp 2 (H × H)) f A0 = F0 := by
    simpa [A0, F0] using diag_cfc (K := H) hf hA h0self
      hσA (zero_spectrum h0)
  have hcfX :
      cfcR (ℋ := WithLp 2 (H × H)) f X =
        star (↑U : L (WithLp 2 (H × H))) * F0 * (↑U : L _) := by
    calc
      cfcR (ℋ := WithLp 2 (H × H)) f X =
          star (↑U : L (WithLp 2 (H × H))) *
            cfcR (ℋ := WithLp 2 (H × H)) f A0 * (↑U : L _) := by
            simpa [X] using unitary_cfc (K := WithLp 2 (H × H)) hf hA0self hσA0 U
      _ = star (↑U : L (WithLp 2 (H × H))) * F0 * (↑U : L _) := by rw [hcfA0]
  have hcfY :
      cfcR (ℋ := WithLp 2 (H × H)) f Y =
        star (↑V : L (WithLp 2 (H × H))) * F0 * (↑V : L _) := by
    calc
      cfcR (ℋ := WithLp 2 (H × H)) f Y =
          star (↑V : L (WithLp 2 (H × H))) *
            cfcR (ℋ := WithLp 2 (H × H)) f A0 * (↑V : L _) := by
            simpa [Y] using unitary_cfc (K := WithLp 2 (H × H)) hf hA0self hσA0 V
      _ = star (↑V : L (WithLp 2 (H × H))) * F0 * (↑V : L _) := by rw [hcfA0]
  have hcfXblock :
      cfcR (ℋ := WithLp 2 (H × H)) f X =
        blockCLM R
          (-(star C * cfcR (ℋ := H) f A * E) + D * cfcR (ℋ := H) f 0 * star C)
          (-(E * cfcR (ℋ := H) f A * C) + C * cfcR (ℋ := H) f 0 * D)
          T := by
    rw [hcfX]
    dsimp only [F0, U, U0]
    rw [show HansenPedersen.Internal.diagMapCLM (cfcR (ℋ := H) f A) (cfcR (ℋ := H) f 0) =
          blockCLM (cfcR (ℋ := H) f A) 0 0 (cfcR (ℋ := H) f 0) by
          simp [blockCLM_zero_zero]]
    rw [star_juliaBlock_mul_diag_mul_juliaBlock (K := H) C E D
      (cfcR (ℋ := H) f A) (cfcR (ℋ := H) f 0) hEstar hDstar]
  have hcfYblock :
      cfcR (ℋ := WithLp 2 (H × H)) f Y =
        blockCLM R
          (star C * cfcR (ℋ := H) f A * E - D * cfcR (ℋ := H) f 0 * star C)
          (E * cfcR (ℋ := H) f A * C - C * cfcR (ℋ := H) f 0 * D)
          T := by
    rw [hcfY, hVblock]
    dsimp only [F0]
    rw [show HansenPedersen.Internal.diagMapCLM (cfcR (ℋ := H) f A) (cfcR (ℋ := H) f 0) =
          blockCLM (cfcR (ℋ := H) f A) 0 0 (cfcR (ℋ := H) f 0) by
          simp [blockCLM_zero_zero]]
    rw [star_signedJuliaBlock_mul_diag_mul_signedJuliaBlock (K := H) C E D
      (cfcR (ℋ := H) f A) (cfcR (ℋ := H) f 0) hEstar hDstar]
  have hrhs :
      (1 / 2 : ℝ) •
          (cfcR (ℋ := WithLp 2 (H × H)) f X + cfcR (ℋ := WithLp 2 (H × H)) f Y) =
        HansenPedersen.Internal.diagMapCLM R T := by
    rw [hcfXblock, hcfYblock]
    exact half_smul_add_blockCLM_of_neg R _ _ _ _ T (by abel) (by abel)
  /- Step 5: Apply midpoint convexity on the dilation to obtain a diagonal block inequality. -/
  have hconv :
      cfcR (ℋ := WithLp 2 (H × H)) f ((1 / 2 : ℝ) • (X + Y)) ≤
        (1 / 2 : ℝ) •
          (cfcR (ℋ := WithLp 2 (H × H)) f X + cfcR (ℋ := WithLp 2 (H × H)) f Y) := by
    have h := hConv (t := (1 / 2 : ℝ)) hXself hYself (by norm_num)
      (by norm_num) hσX hσY
    norm_num at h
    simpa only [smul_add] using h
  have hdiag :
      HansenPedersen.Internal.diagMapCLM (cfcR (ℋ := H) f M) (cfcR (ℋ := H) f N) ≤
        HansenPedersen.Internal.diagMapCLM R T := by
    rw [hcfavg, hrhs] at hconv
    exact hconv
  /- Step 6: Read the first diagonal block and discard the f 0 defect term. -/
  have hRself : IsSelfAdjoint R := by
    dsimp [R]
    refine (star_mul_selfAdjoint_mul
      (K := H)
      (T := cfcR (ℋ := H) f A)
      (C := C)
      (HansenPedersen.isSelfAdjoint_cfcR (K := H) (f := f) (A := A))).add ?_
    simpa [D, hDstar] using
      (star_mul_selfAdjoint_mul
        (K := H)
        (T := cfcR (ℋ := H) f 0)
        (C := D)
        (HansenPedersen.isSelfAdjoint_cfcR (K := H) (f := f) (A := 0)))
  have hcfM_le : cfcR (ℋ := H) f M ≤ R := by
    exact diagMapCLM_fst_le_of_le
      (K := H)
      (HansenPedersen.isSelfAdjoint_cfcR (K := H) (f := f) (A := M))
      hRself
      hdiag
  have hcf0_term_nonpos : D * cfcR (ℋ := H) f 0 * D ≤ 0 := by
    calc
      D * cfcR (ℋ := H) f 0 * D = (f 0 : ℝ) • (D * D) :=
        mul_cfcR_zero_mul f D
      _ ≤ (0 : ℝ) • (D * D) := by
        exact smul_le_smul_of_nonneg_right hf0
          (by simpa [D, hDstar] using star_mul_self_nonneg D)
      _ = 0 := by simp
  have hR_le : R ≤ star C * cfcR (ℋ := H) f A * C := by
    simpa [R] using add_le_add_left hcf0_term_nonpos (star C * cfcR (ℋ := H) f A * C)
  exact le_trans hcfM_le hR_le
end JensenOperatorInequality.IntervalCompression
