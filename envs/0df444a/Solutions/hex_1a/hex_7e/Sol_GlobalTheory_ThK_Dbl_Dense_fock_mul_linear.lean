-- Prove2me | solution 1 for GlobalTheory.ThK.Dbl.Dense.fock_mul_linear
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T23:22:22.175527+00:00
-- url     : https://prove2.me/submissions/2353f680-35a5-415e-9518-ddf29fb1f203

import Mathlib
import Definitions.hex_bc.hex_ad.Def_Development_WeilBound_ThetaLifts_LatticeBasics_IsCompactIntV
import Definitions.hex_99.hex_f5.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExtensionEmbeddingEvInfRealAd
import Definitions.hex_98.hex_c4.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_EqZeroOfPiInf
import Definitions.hex_9e.hex_87.Def_Development_AutomorphicSpectrum_Proofs_TwistedProofs_ExistsAdelePiInf
import Definitions.hex_ec.hex_00.Def_Development_WeilBound_ThetaLifts_LatticeBasics_ExistsRealStructure
import Theorems.hex_77.hex_c5.Thm_GlobalTheory_ThK_Dbl_Dense_at_reAd
import Theorems.hex_3b.hex_b0.Thm_GlobalTheory_ThK_Dbl_Dense_evI_reAd
import Theorems.hex_37.hex_23.Thm_GlobalTheory_ThK_Dbl_Dense_evI_zero
import Theorems.hex_35.hex_26.Thm_GlobalTheory_ThK_Dbl_Dense_exists_linForm_eq
import Theorems.hex_4e.hex_5f.Thm_GlobalTheory_ThK_Dbl_Dense_hasDerivAt_line
import Theorems.hex_ed.hex_d9.Thm_GlobalTheory_ThK_Dbl_Dense_phase_line
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.Dbl GlobalTheory.ThK.Dbl.Dense
open scoped TensorProduct NNReal Matrix SchwartzMap LineDeriv
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Matrix
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
theorem solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n d : ℕ)
    (Y : Spc F E n) (Z : Spc F E d) (Mo : Model σ Y Z)
    (ψ : AddChar (AF F) ℂ) (τ : ∀ w : InfinitePlace F, GlobalTheory.AdelicU.EmbOver E w), IsStd ψ →
    ∀ (l : (Fin n × Fin d → mixedEmbedding.mixedSpace F) →ₗ[ℝ] ℝ) (f f₁ : SInf F (Fin n × Fin d)),
      f ∈ Mo.Pol ψ τ → (∀ x, f₁ x = (l x : ℂ) * f x) → f₁ ∈ Mo.Pol ψ τ := by
  intro F E _ _ _ _ _ σ n d Y Z Mo ψ τ hψ l f f₁ hf h₁
  obtain ⟨B, hB⟩ := exists_linForm_eq l
  let b : Fin n × Fin d → AF F := fun i => reAd (B i)
  have hb : At (evI F) b := at_reAd B
  have hBe : (fun i => evI F (b i)) = B := funext fun i => evI_reAd (B i)
  let u := Mo.co.e.symm (0, b)
  have hu : At (evI F) u := by
    intro s hs
    show s • Mo.co.e.symm (0, b) = 0
    rw [← map_smul, Prod.smul_mk, smul_zero, hb s hs]
    exact map_zero _
  let c : ℂ := -(2 * Real.pi * Complex.I)
  have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero]
  have hact : ActsD (evI F) (Mo.heisLine ψ u) f (c • f₁) := by
    intro r hr x
    have key : (fun t : ℝ => Mo.heisLine ψ u t (tens (evI F) f r) x) =
        fun t : ℝ => Complex.exp (-(2 * Real.pi * Complex.I) *
          ((t * linForm (fun i => evI F (b i)) (fun i => evI F (x i)) + t ^ 2 * 0 : ℝ) : ℂ)) *
          (f ((fun i => evI F (x i)) + t • (0 : Fin n × Fin d → mixedEmbedding.mixedSpace F)) * r x) := by
      funext t
      show GlobalTheory.WeilM.schr ψ (Mo.co.e (realAd F t • u)) _ x = _
      rw [map_smul, LinearEquiv.apply_symm_apply]
      show ψ (x ⬝ᵥ (realAd F t • b) + ⅟(2 : AF F) * ((realAd F t • (0 : Fin n × Fin d → AF F)) ⬝ᵥ (realAd F t • b))) *
        tens (evI F) f r (x + realAd F t • (0 : Fin n × Fin d → AF F)) = _
      rw [phase_line ψ hψ 0 b x hb t]
      simp [tens, evI_zero]
    rw [key]
    refine (hasDerivAt_line f _ _ _ _ (r x)).congr_deriv ?_
    show _ = (c • f₁) (fun i => evI F (x i)) * r x
    rw [SchwartzMap.smul_apply, h₁, hBe, ← hB, map_zero, zero_add, smul_eq_mul]
    simp only [c]
    ring
  have hmem : c • f₁ ∈ Mo.Pol ψ τ := by
    refine Submodule.mem_sInf.mpr fun N hN => hN.2 u hu f (Submodule.mem_sInf.mp hf N hN) _ hact
  have := (Mo.Pol ψ τ).smul_mem c⁻¹ hmem
  rwa [smul_smul, inv_mul_cancel₀ hc, one_smul] at this
