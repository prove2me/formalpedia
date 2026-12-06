-- Prove2me | solution 1 for GlobalTheory.T.unipotent_matrix_continuous_coordinates
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T18:02:58.705658+00:00
-- url     : https://prove2.me/submissions/3afdaf98-75b2-4fd7-8240-e4813a6fb792

import Mathlib
import Definitions.hex_22.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinates
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_c7.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipotentMatrixContinuousCoordinatesStatement
import Theorems.hex_dd.hex_85.Thm_GlobalTheory_ThK_UnipMat_basM_isUnit
import Theorems.hex_ed.hex_3c.Thm_GlobalTheory_ThK_UnipMat_cases3
import Theorems.hex_ef.hex_ec.Thm_GlobalTheory_ThK_UnipMat_colE_last
import Theorems.hex_c1.hex_06.Thm_GlobalTheory_ThK_UnipMat_colE_mid
import Theorems.hex_cd.hex_8c.Thm_GlobalTheory_ThK_UnipMat_colE_zero
import Theorems.hex_4f.hex_3a.Thm_GlobalTheory_ThK_UnipMat_fA_add_left
import Theorems.hex_86.hex_b0.Thm_GlobalTheory_ThK_UnipMat_fA_incV
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_ThK_UnipMat_fA_mat
import Theorems.hex_f5.hex_57.Thm_GlobalTheory_ThK_UnipMat_fA_smul_left
import Theorems.hex_75.hex_5f.Thm_GlobalTheory_ThK_UnipMat_fA_sub_smul_right
import Theorems.hex_72.hex_9d.Thm_GlobalTheory_ThK_UnipMat_gramM_isUnit
import Theorems.hex_dc.hex_22.Thm_GlobalTheory_ThK_UnipMat_unip_le
import Theorems.hex_51.hex_a5.Thm_GlobalTheory_ThK_UnipMat_vecMul_gramM
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (σ : E →ₐ[F] E)
theorem Psi_cont {d₁ : ℕ} (J : Matrix (Fin (d₁ + 2)) (Fin (d₁ + 2)) E) (H' : Plane E (d₁ + 2) d₁) :
    Continuous (Psi σ J H') := by
  haveI : IsTopologicalRing (AE F E) := IsModuleTopology.isTopologicalRing (AF F) (AE F E)
  have hcA : Continuous (cA σ) := by
    have := IsModuleTopology.continuous_of_linearMap (R := AF F) (A := AE F E) (B := AE F E) (cA σ).toLinearMap
    simpa using this
  have hrv : Continuous fun p : (Fin d₁ → AE F E) × AE F E => rv σ J H' p.1 p.2 := by
    refine continuous_pi (cases3 ?_ (fun j => ?_) ?_)
    · simp only [rv, Matrix.cons_val_zero]; exact continuous_const
    · simp only [rv, Matrix.cons_val_succ, Fin.snoc_castSucc]
      exact continuous_const.sub ((hcA.comp ((continuous_apply j).comp continuous_fst)).mul continuous_const)
    · simp only [rv, Matrix.cons_val_succ, Fin.snoc_last]; exact continuous_snd
  have hq : Continuous fun p : (Fin d₁ → AE F E) × AE F E => Matrix.of (fun i k => qc σ J H' p.1 p.2 k i) := by
    refine continuous_matrix fun i => cases3 ?_ (fun j => ?_) ?_
    · simp only [Matrix.of_apply, qc, Matrix.cons_val_zero]; exact continuous_const
    · simp only [Matrix.of_apply, qc, Matrix.cons_val_succ, Fin.snoc_castSucc, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      exact continuous_const.add (((continuous_apply j).comp
        (continuous_fst : Continuous fun p : (Fin d₁ → AE F E) × AE F E => p.1)).mul continuous_const)
    · simp only [Matrix.of_apply, qc, Matrix.cons_val_succ, Fin.snoc_last]
      exact (continuous_apply i).comp (hrv.matrix_vecMul continuous_const)
  exact hq.matrix_mul continuous_const
end GlobalTheory.ThK.UnipMat
end
end
section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipMat
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
theorem mat_eq_Psi {B : Base F E} {d₁ r s i₀ i₁ : ℕ} {W : Spc F E (d₁ + 2)} {W₁ : Spc F E d₁}
    {H' : Plane E (d₁ + 2) d₁} (hW : W.IsSkew σ B r s) (hA : H'.IsAdapted σ B W W₁ i₀ i₁) (u : UA σ W.J)
    (hu : u ∈ unipS σ W.J H') : mat u = Psi σ W.J H' (coA σ W.J H' u, coC σ W.J H' u) := by
  obtain ⟨h1, h2⟩ := hu
  have hι : ∀ j, incM F H'.ι *ᵥ Pi.single j 1 = incV F (H'.ι.col j) := fun j => by
    rw [Matrix.mulVec_single_one]; ext i; simp [incM, incV]
  choose a ha using fun j => h2 (Pi.single j 1)
  simp only [hι] at ha
  have hXY : fA σ W.J (incV F H'.x) (incV F H'.y) = 1 := by rw [fA_incV, hA.xy, map_one]
  have hιY : ∀ j, fA σ W.J (incV F (H'.ι.col j)) (incV F H'.y) = 0 := fun j => by
    rw [fA_incV, ← Matrix.mulVec_single_one, (hA.orth _).2, map_zero]
  have hcoA : coA σ W.J H' u = a := by
    funext j
    simp only [coA]
    rw [hι, ha, fA_add_left, fA_smul_left, hιY, hXY]; ring
  have hP := (Matrix.isUnit_iff_isUnit_det _).mp (basM_isUnit σ hW hA)
  have hN := (Matrix.isUnit_iff_isUnit_det _).mp (gramM_isUnit σ hW hA)
  have hPA : incM F (basM H') * incM F (basM H')⁻¹ = 1 := by
    rw [incM, incM, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hP]; simp
  have hNA : incM F (gramM σ W.J H') * incM F (gramM σ W.J H')⁻¹ = 1 := by
    rw [incM, incM, ← Matrix.map_mul, Matrix.mul_nonsing_inv _ hN]; simp
  have hcol : ∀ k, mat u *ᵥ incV F (colE H' k) = qc σ W.J H' a (coC σ W.J H' u) k := by
    refine cases3 ?_ (fun j => ?_) ?_
    · rw [colE_zero]; simp only [qc, Matrix.cons_val_zero]; exact h1
    · rw [colE_mid]; simp only [qc, Matrix.cons_val_succ, Fin.snoc_castSucc]; exact ha j
    · rw [colE_last]; simp only [qc, Matrix.cons_val_succ, Fin.snoc_last]
      have hr : (mat u *ᵥ incV F H'.y) ᵥ* incM F (gramM σ W.J H') = rv σ W.J H' a (coC σ W.J H' u) := by
        rw [vecMul_gramM]
        refine funext (cases3 ?_ (fun j => ?_) ?_)
        · simp only [colE_zero, rv, Matrix.cons_val_zero]
          calc fA σ W.J (mat u *ᵥ incV F H'.y) (incV F H'.x)
              = fA σ W.J (mat u *ᵥ incV F H'.y) (mat u *ᵥ incV F H'.x) := by rw [h1]
            _ = _ := fA_mat σ u _ _
        · simp only [colE_mid, rv, Matrix.cons_val_succ, Fin.snoc_castSucc]
          have he : incV F (H'.ι.col j) = mat u *ᵥ (incV F (H'.ι.col j) - a j • incV F H'.x) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_smul, ha j, h1]; abel
          calc fA σ W.J (mat u *ᵥ incV F H'.y) (incV F (H'.ι.col j))
              = fA σ W.J (mat u *ᵥ incV F H'.y) (mat u *ᵥ (incV F (H'.ι.col j) - a j • incV F H'.x)) := by
                rw [← he]
            _ = fA σ W.J (incV F H'.y) (incV F (H'.ι.col j) - a j • incV F H'.x) := fA_mat σ u _ _
            _ = _ := fA_sub_smul_right σ W.J _ _ _ _
        · simp only [colE_last, rv, Matrix.cons_val_succ, Fin.snoc_last]; rfl
      rw [← hr, Matrix.vecMul_vecMul, hNA, Matrix.vecMul_one]
  have hmul : mat u * incM F (basM H') = Matrix.of (fun i k => qc σ W.J H' a (coC σ W.J H' u) k i) := by
    ext i k
    rw [Matrix.of_apply, ← hcol k]
    simp [Matrix.mul_apply, Matrix.mulVec, dotProduct, incM, incV, basM]
  rw [hcoA]
  simp only [Psi]
  rw [← hmul, Matrix.mul_assoc, hPA, Matrix.mul_one]
end GlobalTheory.ThK.UnipMat
end
end
section
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
namespace GlobalTheory.ThK.UnipDom
theorem matEq : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E)
    (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ →
    W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ Ψ : (Fin d₁ → AE F E) × AE F E → Matrix (Fin d) (Fin d) (AE F E),
      Continuous Ψ ∧ ∀ u ∈ unip σ W H', mat u = Ψ (coA σ W.J H' u, coC σ W.J H' u) := by
  intro F E _ _ _ _ _ σ B d d₁ W W₁ H' r s i₀ i₁ _ hW hA
  obtain rfl := hA.rank
  exact ⟨UnipMat.Psi σ W.J H', UnipMat.Psi_cont σ W.J H',
    fun u hu => UnipMat.mat_eq_Psi σ hW hA u (UnipMat.unip_le σ W H' hu)⟩
end GlobalTheory.ThK.UnipDom
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
set_option maxHeartbeats 1000000
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (B : Base F E) (d d₁ : ℕ) (W : Spc F E d) (W₁ : Spc F E d₁) (H' : Plane E d d₁) (r s i₀ i₁ : ℕ), IsCMExt F E σ → W.IsSkew σ B r s → H'.IsAdapted σ B W W₁ i₀ i₁ → ∃ Ψ : (Fin d₁ → AE F E) × AE F E → Matrix (Fin d) (Fin d) (AE F E), Continuous Ψ ∧ ∀ u ∈ unip σ W H', mat u = Ψ (coA σ W.J H' u, coC σ W.J H' u) := by
  first | exact @GlobalTheory.ThK.UnipDom.matEq | exact GlobalTheory.ThK.UnipDom.matEq | (intros; apply GlobalTheory.ThK.UnipDom.matEq <;> assumption)
