-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.RedCov.Levi.exists_levi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T10:52:07.361928+00:00
-- url     : https://prove2.me/submissions/c6470e58-09aa-400c-8e7c-c64898e600f3

import Mathlib
import Definitions.hex_56.hex_61.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RatVInjective
import Definitions.hex_21.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WittFrameReduceRank
import Theorems.hex_2f.hex_f2.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_det_ne
import Theorems.hex_b5.hex_57.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_exists_fr_witt
import Theorems.hex_0b.hex_65.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_P_tlX
import Theorems.hex_2b.hex_5a.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_P_tlY
import Theorems.hex_a5.hex_ed.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_witt
import Theorems.hex_84.hex_4c.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_continuous_iG
import Theorems.hex_2b.hex_df.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_iG_rat
import Theorems.hex_d7.hex_54.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_iG_sends
import Theorems.hex_5f.hex_1d.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_iG_minParOne
import Theorems.hex_a7.hex_73.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_iG_tor
import Theorems.hex_c3.hex_db.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_iG_comm
import Theorems.hex_fd.hex_56.Thm_GlobalTheory_CompanionTheory_RedCov_Levi_Fr_dec
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc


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
open Matrix
open Formalism.UG (cT cT_mul cT_one UJ bc)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.RedCov GlobalTheory.CompanionTheory.RedCov.Levi
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet PositivityTheory.ThKR GlobalTheory.CompanionTheory.RedCov
open Formalism.UG (cT)
open scoped TensorProduct NNReal ENNReal
namespace GlobalTheory.CompanionTheory.RedCov.Levi
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ → ∀ (n : ℕ) (J : Matrix (Fin n) (Fin n) E), IsHermND σ J → ∀ (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E), IsWittFrame σ J X Y → ∃ (n' : ℕ) (J' : Matrix (Fin n') (Fin n') E) (X' Y' : Matrix (Fin n') (Fin r) E) (ι : GAd σ J' →* GAd σ J), IsHermND σ J' ∧ IsWittFrame σ J' X' Y' ∧ Continuous ι ∧ (∀ γ ∈ ratPts σ J', ι γ ∈ ratPts σ J) ∧ (∀ g', Sends σ J (ι g') (Xᵀ 0) (Xᵀ 0)) ∧ (∀ q ∈ minParOne σ J' X', ι q ∈ minParOne σ J X) ∧ ∀ a, IsTorus σ J X Y a → (∀ a', IsTorus σ J' X' Y' a' → ∀ s', ι (a' s') = a (Fin.cons 0 s')) ∧ (∀ (s₁ : ℝ) g', Commute (a (Fin.cons s₁ 0)) (ι g')) ∧ ∀ p ∈ minPar σ J X, ∃ g', ∃ q₀ ∈ minParOne σ J X, ∃ s₁ : ℝ, p = q₀ * a (Fin.cons s₁ 0) * ι g' ∧ ∀ h', (ι h')⁻¹ * q₀ * ι h' ∈ minParOne σ J X := by
  intro F E _ _ _ _ _ σ hσ n J hJ r X Y hW
  obtain ⟨m, J', P, Q, h₀⟩ := exists_fr_witt hσ hJ hW
  have hJ' : IsHermND σ J' :=
    ⟨fun i j => congrFun (congrFun h₀.herm' i) j, h₀.det_ne hJ.2⟩
  have hW' := h₀.witt hW
  have hA := h₀.ad hσ
  have hX : adMat F P * adMat F (Q * tl X) = adMat F (tl X) := by rw [← Matrix.map_mul, h₀.P_tlX hW]
  have hY : adMat F P * adMat F (Q * tl Y) = adMat F (tl Y) := by rw [← Matrix.map_mul, h₀.P_tlY hW]
  refine ⟨m, J', Q * tl X, Q * tl Y, hA.iG, hJ', hW', hA.continuous_iG, fun γ hγ => h₀.iG_rat hσ hγ, hA.iG_sends,
    fun q hq => hA.iG_minParOne hX hq, fun a ha => ⟨fun a' ha' s' => hA.iG_tor hσ hJ hW hJ' hW' hX hY ha ha' s',
      fun s₁ g' => hA.iG_comm hσ hJ hW ha s₁ g', fun p hp => hA.dec hσ hJ hW hX ha hp⟩⟩
end GlobalTheory.CompanionTheory.RedCov.Levi
