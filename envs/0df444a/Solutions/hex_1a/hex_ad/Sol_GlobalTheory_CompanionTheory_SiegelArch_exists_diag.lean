-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelArch.exists_diag
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:35:53.744177+00:00
-- url     : https://prove2.me/submissions/752ece1c-609e-4bf7-a732-51e96bb92e3d

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_8b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdaptedMajorant
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqDiagonalOfUpperTriangularOfUnitary
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Theorems.hex_c1.hex_da.Thm_GlobalTheory_CompanionTheory_SiegelArch_map_adMat
import Theorems.hex_43.hex_56.Thm_GlobalTheory_CompanionTheory_SiegelArch_map_adMat_fin
import Theorems.hex_22.hex_5b.Thm_GlobalTheory_CompanionTheory_SiegelArch_map_matHom
import Theorems.hex_b1.hex_b1.Thm_GlobalTheory_CompanionTheory_SiegelArch_map_matHom_fin
import Theorems.hex_41.hex_1d.Thm_GlobalTheory_CompanionTheory_SiegelArch_tensMat_ext
import Theorems.hex_4d.hex_a0.Thm_GlobalTheory_CompanionTheory_SiegelArch_tens_ext
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false

section
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal ComplexOrder
namespace GlobalTheory.CompanionTheory.SiegelArch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} {w : InfinitePlace F}
theorem frame_coeff (hcm : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) {g : GAd σ J} (hg : g ∈ infPts σ J)
    {Q : Matrix (Fin r) (Fin n) E} {X : Matrix (Fin n) (Fin r) E} (hQ : Q * X = 1)
    (h : ∀ w, ∃ Bw : Matrix (Fin r) (Fin r) ℂ,
      archMat σ J (τ w) (projArch σ J w g) * X.map (τ w).1 = X.map (τ w).1 * Bw) :
    ∃ B : Matrix (Fin r) (Fin r) (AF F ⊗[F] E), (matHom _ σ J g).1 * adMat F X = adMat F X * B ∧
      B.map (finPart F E) = 1 ∧ ∀ w (Bw : Matrix (Fin r) (Fin r) ℂ),
        archMat σ J (τ w) (projArch σ J w g) * X.map (τ w).1 = X.map (τ w).1 * Bw → B.map (evC (τ w)) = Bw := by
  have hinf : ∀ w (Bw : Matrix (Fin r) (Fin r) ℂ),
      archMat σ J (τ w) (projArch σ J w g) * X.map (τ w).1 = X.map (τ w).1 * Bw →
      (adMat F Q * (matHom _ σ J g).1 * adMat F X).map (evC (τ w)) = Bw := by
    intro w Bw hB
    rw [Matrix.map_mul, Matrix.map_mul, map_adMat, map_adMat, map_matHom, Matrix.mul_assoc, hB, ← Matrix.mul_assoc,
      ← Matrix.map_mul, hQ, Matrix.map_one _ (map_zero _) (map_one _), Matrix.one_mul]
  have hfin : (adMat F Q * (matHom _ σ J g).1 * adMat F X).map (finPart F E) = 1 := by
    rw [Matrix.map_mul, Matrix.map_mul, map_adMat_fin, map_adMat_fin, map_matHom_fin J hg, Matrix.mul_one,
      ← Matrix.map_mul, hQ, Matrix.map_one _ (map_zero _) (map_one _)]
  refine ⟨_, tensMat_ext hcm τ (fun w => ?_) ?_, hfin, hinf⟩
  · obtain ⟨Bw, hB⟩ := h w
    rw [Matrix.map_mul, Matrix.map_mul (L := adMat F X), hinf w Bw hB, map_adMat, map_matHom]
    exact hB
  · rw [Matrix.map_mul, Matrix.map_mul (L := adMat F X), hfin, map_matHom_fin J hg, Matrix.one_mul, Matrix.mul_one]
end GlobalTheory.CompanionTheory.SiegelArch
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
set_option linter.unusedSectionVars false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR
open Formalism.UG (cT)
open GlobalTheory.Orb (archMat)
open scoped TensorProduct NNReal ENNReal ComplexOrder
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelArch
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} {w : InfinitePlace F}
theorem solution (hcm : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w) {g : GAd σ J} (hg : g ∈ infPts σ J)
    {Q : Matrix (Fin r) (Fin n) E} {X : Matrix (Fin n) (Fin r) E} (hQ : Q * X = 1)
    (h : ∀ w, ∃ d : Fin r → ℂ,
      archMat σ J (τ w) (projArch σ J w g) * X.map (τ w).1 = X.map (τ w).1 * diagonal d) :
    ∃ d : Fin r → AF F ⊗[F] E, (matHom _ σ J g).1 * adMat F X = adMat F X * diagonal d := by
  choose d he using h
  obtain ⟨B, h1, h2, h3⟩ := frame_coeff J hcm τ hg hQ fun w => ⟨_, he w⟩
  have hB : B = diagonal fun i => B i i := by
    ext i j
    by_cases e : i = j
    · subst e
      simp
    · rw [Matrix.diagonal_apply_ne _ e]
      refine tens_ext hcm τ (fun w => ?_) ?_
      · have := congrFun (congrFun (h3 w _ (he w)) i) j
        rw [Matrix.map_apply] at this
        rw [this, Matrix.diagonal_apply_ne _ e, map_zero]
      · have := congrFun (congrFun h2 i) j
        rw [Matrix.map_apply] at this
        rw [this, map_zero, Matrix.one_apply_ne e]
  exact ⟨fun i => B i i, by rw [← hB]; exact h1⟩
