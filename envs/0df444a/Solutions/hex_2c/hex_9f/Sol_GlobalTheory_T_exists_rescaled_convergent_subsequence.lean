-- Prove2me | solution 1 for GlobalTheory.T.exists_rescaled_convergent_subsequence
-- status  : ACCEPTED   (prove)
-- author  : @garyholm
-- created : 2026-12-16T13:43:43.054028+00:00
-- url     : https://prove2.me/submissions/ccb45fd1-094a-4657-ade5-47cccc7d8d67

import Mathlib
import Definitions.hex_76.hex_a8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRescaledConvergentSubsequence
import Definitions.hex_7c.hex_77.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FinStable
import Definitions.hex_a4.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRescaledConvergentSubsequenceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC GlobalTheory.SmGL GlobalTheory.DiscSpec GlobalTheory.CompanionTheory.CTFin PositivityTheory.Rg.Rs PositivityTheory.Rg.Rs.InducedTensorMap
open PositivityTheory.Rg.BcB.E PositivityTheory.Rg.BcB.SpectralAccumulation GlobalTheory.CompanionTheory.LimV
open scoped ContDiff
set_option maxHeartbeats 1000000
theorem _root_.solution : ∀ {M : Type} [AddCommGroup M] [Module ℂ M] [FiniteDimensional ℂ M] (g : ℕ → M), (∀ k, g k ≠ 0) → ∃ (c : ℕ → ℂ) (φ : ℕ → ℕ) (G : M), StrictMono φ ∧ G ≠ 0 ∧ ∀ ℓ : Module.Dual ℂ M, Tendsto (fun k => c k * ℓ (g (φ k))) atTop (𝓝 (ℓ G)) := by
  intro M _ _ _ g hg
  let b := Module.finBasis ℂ M
  let e := b.equivFun
  let v : ℕ → (Fin (Module.finrank ℂ M) → ℂ) := fun k => e (g k)
  have hv : ∀ k, v k ≠ 0 := by
    intro k h
    apply hg k
    apply e.injective
    simpa [v] using h
  let w : ℕ → (Fin (Module.finrank ℂ M) → ℂ) := fun k => ((‖v k‖⁻¹ : ℝ) : ℂ) • v k
  have hw : ∀ k, w k ∈ Metric.sphere (0 : Fin (Module.finrank ℂ M) → ℂ) 1 := by
    intro k
    rw [mem_sphere_zero_iff_norm, norm_smul, Complex.norm_real, Real.norm_eq_abs, abs_inv, abs_norm,
      inv_mul_cancel₀ (norm_ne_zero_iff.2 (hv k))]
  obtain ⟨W, hW, φ, hφ, hlim⟩ := (isCompact_sphere (0 : Fin (Module.finrank ℂ M) → ℂ) 1).tendsto_subseq hw
  refine ⟨fun k => ((‖v (φ k)‖⁻¹ : ℝ) : ℂ), φ, e.symm W, hφ, ?_, ?_⟩
  · intro h
    have h0 : W = 0 := by simpa using congrArg e h
    rw [h0] at hW
    simp at hW
  · intro ℓ
    let ℓ' : (Fin (Module.finrank ℂ M) → ℂ) →L[ℂ] ℂ := LinearMap.toContinuousLinearMap (ℓ.comp e.symm.toLinearMap)
    have hc : Tendsto (fun k => ℓ' (w (φ k))) atTop (𝓝 (ℓ' W)) := (ℓ'.continuous.tendsto W).comp hlim
    convert hc using 1
    · funext k
      simp [ℓ', w, v]
    · simp [ℓ']
