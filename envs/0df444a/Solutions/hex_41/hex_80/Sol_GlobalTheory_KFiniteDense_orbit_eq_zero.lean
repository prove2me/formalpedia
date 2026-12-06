-- Prove2me | solution 1 for GlobalTheory.KFiniteDense.orbit_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T06:35:51.424828+00:00
-- url     : https://prove2.me/submissions/aeca32b1-978e-416f-94fb-669ee48d1b53

import Mathlib
import Definitions.hex_d1.hex_5e.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_KTypeExtension
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_b0.hex_44.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__HasDRepIffHasDerivAt_dc9ea9b8b1bb4d2b
import Definitions.hex_89.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemKFinOfMemLowT
import Definitions.hex_cc.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsSmoothCuspFormFrechetModerateGrowthRepStatement
import Definitions.hex_9c.hex_88.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsVacFOfIsVacVec
import Definitions.hex_c5.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsKFinDRep
import Definitions.hex_89.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWordTranslate
import Definitions.hex_8a.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SobolevFormEqZeroOnSmoothOfKFiniteDiscreteSeries
import Theorems.hex_72.hex_c4.Thm_GlobalTheory_KFiniteDense_coef_eq_zero
import Theorems.hex_01.hex_d8.Thm_Formalism_REAL_mul_exp_neg_polarLog_mem_compact
import Theorems.hex_8a.hex_96.Thm_Formalism_REAL_polarLog_mem_hermitian_part
import Theorems.hex_ca.hex_f8.Thm_Formalism_REAL_polar_decomposition_eq
import Theorems.hex_4a.hex_fb.Thm_GlobalTheory_TypeSum_K_le_UJ
import Theorems.hex_9d.hex_09.Thm_GlobalTheory_TypeSum_exp_mem_UJ
import Theorems.hex_44.hex_45.Thm_GlobalTheory_TypeSum_isKFin_translate
import Theorems.hex_9b.hex_f3.Thm_GlobalTheory_TypeSum_sigma_mul
import Theorems.hex_11.hex_28.Thm_GlobalTheory_TypeSum_sobCont_translate


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Classical Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.KFiniteDense
open Formalism.REAL Formalism.MainNotions.S GlobalTheory.SmoothGlob GlobalTheory.TypeSum
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {σ : Mx n → (H →L[ℂ] H)}
namespace GlobalTheory.KFiniteDense
theorem _root_.solution (hHC : GlobalTheory.Published.HarishChandraModules) (h : Std ε σ) {ℓ : H →ₗ[ℂ] ℂ}
    (hℓ : Sobolev₂ (lieSet ε) σ ℓ) (h0 : ∀ u, IsKFin ε σ u → ℓ u = 0) {v : H} (hv : IsKFin ε σ v) {g : Mx n}
    (hg : g ∈ UJset ε) : ℓ (σ g v) = 0 := by
  have hk := mul_exp_neg_polarLog_mem_compact (ε := ε) hg
  have hL' : polarLog g ∈ lieSet ε := (polarLog_mem_hermitian_part (ε := ε) hg).1
  have e : g = (g * NormedSpace.exp (-polarLog g)) * NormedSpace.exp ((1 : ℝ) • polarLog g) := by
    rw [one_smul]; exact polar_decomposition_eq
  rw [e, sigma_mul h.1 (K_le_UJ hk) (exp_mem_UJ hL' 1)]
  exact coef_eq_zero (ℓ := ℓ ∘ₗ (σ (g * NormedSpace.exp (-polarLog g)) : H →ₗ[ℂ] H)) hHC h
    (sobCont_translate h.1 hℓ (K_le_UJ hk)) (fun u hu => h0 _ (isKFin_translate hu hk)) hv hL' 1
end GlobalTheory.KFiniteDense
