-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_analytic_orbit_b94d05da72fd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T13:17:58.089921+00:00
-- url     : https://prove2.me/submissions/a7e6f7be-2079-4c55-9650-0c5038911743

import Mathlib
import Definitions.hex_ca.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_IsSmoothVec
import Definitions.hex_b5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticVectorExponentialSeriesStatement
import Definitions.hex_7a.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_SmoothVectorsInvariantSubspaceStatement
import Definitions.hex_1f.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionOfSmoothVectorStatement
import Definitions.hex_91.hex_b0.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_DerivedActionAdditiveStatement
import Definitions.hex_81.hex_09.Def_CompanionTheory_HarishChandraModules_KFiniteAnalyticVectors_AnalyticIntertwiners_CommutatorAdjointHolds
import Definitions.hex_54.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_AnalyticOnUJOfWordBound
import Theorems.hex_1e.hex_f2.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__HCA_AnalyticWords_exists_series_0c9925a0a3e5
import Theorems.hex_1a.hex_40.Thm_CompanionTheory_D_gk_HC_Jm_sq_A
import Theorems.hex_e5.hex_66.Thm_CompanionTheory_D_gk_HC_UJset_mul_mem
import Theorems.hex_4b.hex_c1.Thm_CompanionTheory_D_gk_HC_exists_logG_A
import Theorems.hex_d4.hex_f0.Thm_CompanionTheory_LimBd_URep_UnitaryRep_IsEquivalent_symm
import Theorems.hex_11.hex_35.Thm_Formalism_MainNotions_Closed_and
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_6b.hex_09.Thm_GlobalTheory_AdelicU_IsRestrProd_congr
import Theorems.hex_77.hex_62.Thm_GlobalTheory_Orb_IsRegClosed_of
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.LinRed GlobalTheory.FlagMeas GlobalTheory.RealInd GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA
open scoped InnerProductSpace ContDiff NNReal ENNReal
open Topology Filter
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.HCA GlobalTheory.CompanionTheory.Hypotheses₂.HCA.AnalyticWords
variable {n : ℕ} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
local notation "Jε" => ReciprocityTheory.ChartRestriction.DS.Jm
variable {ε : Fin n → Bool} {π : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.HCA.AnalyticWords
theorem _root_.solution [CompleteSpace H] (hrep : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) π)
    (hc : ∀ v, ContinuousOn (fun g => π g v) (UJset ε)) {v : H} (hs : IsSmoothVec (UJset ε) π v)
    (hw : WordBound (UJset ε) π v) : GlobalTheory.Published.AnalyticOnUJ ε fun g => π g v := by
  intro g₀ hg₀
  obtain ⟨Φ, hΦ, hΦe⟩ := exists_series hrep hc hs hw
  obtain ⟨L, hL, hL0, hLe⟩ := CompanionTheory.D.gk.HC.exists_logG_A ε
  have hJ : Jε ε * Jε ε = 1 := CompanionTheory.D.gk.HC.Jm_sq_A
  have hg : g₀ᴴ * Jε ε * g₀ = Jε ε := hg₀
  set h : Matrix (Fin n) (Fin n) ℂ := Jε ε * g₀ᴴ * Jε ε with hh
  have h1 : h * g₀ = 1 := by
    rw [hh, Matrix.mul_assoc, Matrix.mul_assoc, ← Matrix.mul_assoc g₀ᴴ, hg, hJ]
  have h2 : g₀ * h = 1 := mul_eq_one_comm.1 h1
  have hU : h ∈ UJset ε := by
    show hᴴ * Jε ε * h = Jε ε
    have e : hᴴ = Jε ε * g₀ * Jε ε := by
      rw [hh, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Jm_herm, Matrix.conjTranspose_conjTranspose,
        Matrix.mul_assoc]
    rw [e, Matrix.mul_assoc _ (Jε ε) (Jε ε), hJ, Matrix.mul_one, Matrix.mul_assoc, h2, Matrix.mul_one]
  let T₀ : (Fin n → Fin n → ℂ) →ₗ[ℝ] (Fin n → Fin n → ℂ) :=
    { toFun := fun z => Matrix.of.symm (h * Matrix.of z)
      map_add' := fun a b => congrArg Matrix.of.symm (Matrix.mul_add h (Matrix.of a) (Matrix.of b))
      map_smul' := fun c a => congrArg Matrix.of.symm (Matrix.mul_smul h c (Matrix.of a)) }
  let T := LinearMap.toContinuousLinearMap T₀
  have hT : T (Matrix.of.symm g₀) = Matrix.of.symm 1 := congrArg Matrix.of.symm h1
  have aL : AnalyticAt ℝ (fun z => L (T z)) (Matrix.of.symm g₀) :=
    AnalyticAt.comp (g := L) (f := T) (hT ▸ hL) (T.analyticAt _)
  have aF : AnalyticAt ℝ (fun z => π g₀ (Φ (L (T z)))) (Matrix.of.symm g₀) :=
    (((π g₀).restrictScalars ℝ).analyticAt _).comp
      (AnalyticAt.comp (g := Φ) (f := fun z => L (T z)) (by rw [hT, hL0]; exact hΦ) aL)
  have t1 : Tendsto T (𝓝 (Matrix.of.symm g₀)) (𝓝 (Matrix.of.symm 1)) := hT ▸ T.continuous.tendsto _
  have t2 : Tendsto (fun z => L (T z)) (𝓝 (Matrix.of.symm g₀)) (𝓝 0) := by
    have := aL.continuousAt.tendsto
    rwa [hT, hL0] at this
  obtain ⟨U, hUp, hUo, hU0⟩ := eventually_nhds_iff.1
    (aF.eventually_analyticAt.and ((t1.eventually hLe).and (t2.eventually hΦe)))
  refine ⟨U, _, hUo, hU0, fun z hz => (hUp z hz).1, fun z hz hzU => ?_⟩
  obtain ⟨-, ⟨e1, e2⟩, e3⟩ := hUp z hz
  have hm : Matrix.of (T z) ∈ UJset ε := CompanionTheory.D.gk.HC.UJset_mul_mem hU hzU
  show π (Matrix.of z) v = π g₀ (Φ (L (T z)))
  rw [e3 (e2 hm), e1, ← ContinuousLinearMap.comp_apply, ← hrep.2 _ hg₀ _ hm]
  congr 2
  show Matrix.of z = g₀ * (h * Matrix.of z)
  rw [← Matrix.mul_assoc, h2, Matrix.one_mul]
end GlobalTheory.CompanionTheory.Hypotheses₂.HCA.AnalyticWords
