-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SiegelArch.good
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:39:30.19892+00:00
-- url     : https://prove2.me/submissions/7c3de6e5-af7f-4c3a-b9c6-63d1ba01db90

import Mathlib
import Definitions.hex_27.hex_62.Def_Development_WeilBound_ThetaLifts_Reductions_SiegelCore
import Definitions.hex_8b.hex_cc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsAdaptedMajorant
import Definitions.hex_68.hex_35.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsUnitaryCommuting
import Definitions.hex_6a.hex_ec.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_EqDiagonalOfUpperTriangularOfUnitary
import Definitions.hex_51.hex_f7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ProjArchOfInfEmbArchPi
import Theorems.hex_c4.hex_80.Thm_GlobalTheory_CompanionTheory_SiegelArch_arch_unitary
import Theorems.hex_1a.hex_ad.Thm_GlobalTheory_CompanionTheory_SiegelArch_exists_diag
import Theorems.hex_27.hex_c5.Thm_GlobalTheory_CompanionTheory_SiegelArch_kInf_le
import Theorems.hex_c1.hex_da.Thm_GlobalTheory_CompanionTheory_SiegelArch_map_adMat
import Theorems.hex_22.hex_5b.Thm_GlobalTheory_CompanionTheory_SiegelArch_map_matHom
import Theorems.hex_79.hex_89.Thm_GlobalTheory_CompanionTheory_SiegelArch_projArch_ofInf_embArchPi
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option linter.unusedSectionVars false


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
theorem solution (hcm : IsCMExt F E σ) (τ : ∀ w : InfinitePlace F, EmbOver E w)
    {P : InfinitePlace F → Matrix (Fin n) (Fin n) ℂ} {Q Q' : Matrix (Fin r) (Fin n) E}
    {X Y : Matrix (Fin n) (Fin r) E} (hQ : Q * X = 1) (hQ' : Q' * Y = 1)
    (hgood : ∀ w, ∀ p : Matrix (Fin n) (Fin n) ℂ, pᴴ * J.map (τ w).1 * p = J.map (τ w).1 → pᴴ * P w * p = P w →
      ∀ B : Matrix (Fin r) (Fin r) ℂ, B.BlockTriangular id → p * X.map (τ w).1 = X.map (τ w).1 * B →
      ∃ d : Fin r → ℂ, p * X.map (τ w).1 = X.map (τ w).1 * diagonal d ∧ p * Y.map (τ w).1 = Y.map (τ w).1 * diagonal d) :
    ∀ p ∈ minPar σ J X, p ∈ kInf σ J τ P → p ∈ leviMin σ J X Y := by
  intro p hp hpK
  have hinf := kInf_le J τ P hpK
  obtain ⟨x, hx, hxp⟩ := hpK
  have hproj : ∀ w, projArch σ J w p = x w := fun w => by
    rw [← hxp]
    exact projArch_ofInf_embArchPi J x w
  obtain ⟨B, hBt, hBe⟩ := hp
  have hw : ∀ w, ∃ d : Fin r → ℂ, archMat σ J (τ w) (projArch σ J w p) * X.map (τ w).1 = X.map (τ w).1 * diagonal d ∧
      archMat σ J (τ w) (projArch σ J w p) * Y.map (τ w).1 = Y.map (τ w).1 * diagonal d := by
    intro w
    refine hgood w _ (arch_unitary J hcm (τ w) _) ?_ (B.map (evC (τ w))) (fun i j hij => ?_) ?_
    · rw [hproj]
      exact hx w (Set.mem_univ w)
    · rw [Matrix.map_apply, hBt hij, map_zero]
    · have := congrArg (fun A => A.map (evC (τ w))) hBe
      simp only [Matrix.map_mul, map_adMat, map_matHom] at this
      exact this
  obtain ⟨d, hd⟩ := exists_diag J hcm τ hinf hQ fun w => (hw w).imp fun _ h => h.1
  obtain ⟨d', hd'⟩ := exists_diag J hcm τ hinf hQ' fun w => (hw w).imp fun _ h => h.2
  exact ⟨d, d', hd, hd'⟩
