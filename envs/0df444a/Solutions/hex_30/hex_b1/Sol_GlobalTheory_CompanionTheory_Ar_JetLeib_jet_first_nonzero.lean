-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.JetLeib.jet_first_nonzero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T14:43:45.3502+00:00
-- url     : https://prove2.me/submissions/c9d83aa0-890b-4ab6-9a73-2b5bff2c7cba

import Mathlib
import Definitions.hex_8a.hex_fe.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsThetaMeanSquareNorm
import Definitions.hex_92.hex_de.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_ZhangDimensionPushDownGrassmannianHeightBounds
import Definitions.hex_f7.hex_98.Def_GroundTheory_HeightsAndTheta_Heights_KernelsLattice
import Definitions.hex_45.hex_76.Def_GroundTheory_HeightsAndTheta_Heights_LatticeLemmas_StatementsBundles
import Definitions.hex_7c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SpecMapCompAppLE
import Definitions.hex_4b.hex_89.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IteratedDerivativeFactor
import Theorems.hex_72.hex_74.Thm_GlobalTheory_CompanionTheory_Ar_JetLeib_jet_mul_first
import Theorems.hex_70.hex_57.Thm_GlobalTheory_CompanionTheory_Ar_CptOrigin_IsFibreWeight_congr
import Theorems.hex_72.hex_39.Thm_GlobalTheory_CompanionTheory_Ar_CxVal_inv
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_fc.hex_bf.Thm_GlobalTheory_CompanionTheory_Ar_SecNorm_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField MeasureTheory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights TensorProduct
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Sl
open GlobalTheory.CompanionTheory.Ar.InvDer
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.JetLeib
namespace GlobalTheory.CompanionTheory.Ar.JetLeib
theorem _root_.solution : ∀ (r : ℕ) (Ψ : Fin r → ℂ → ℂ) (c : Fin r → ℂ) (h F : ℂ → ℂ), (∀ j, AnalyticAt ℂ (Ψ j) 0) → AnalyticAt ℂ F 0 → F 0 ≠ 0 → (∀ᶠ τ in 𝓝 (0 : ℂ), ∑ j, c j * Ψ j τ = h τ * F τ) → ∀ i : ℕ, ((∀ k < i, ∑ j, c j * iteratedDeriv k (Ψ j) 0 = 0) ↔ ∀ k < i, iteratedDeriv k h 0 = 0) ∧ ((∀ k < i, ∑ j, c j * iteratedDeriv k (Ψ j) 0 = 0) → ∑ j, c j * iteratedDeriv i (Ψ j) 0 = F 0 * iteratedDeriv i h 0) := by
  intro r Ψ c h F hΨ hF hF0 hev i
  have hP : AnalyticAt ℂ (fun τ => ∑ j, c j * Ψ j τ) 0 :=
    Finset.analyticAt_fun_sum _ fun j _ => analyticAt_const.mul (hΨ j)
  have hDP : ∀ k : ℕ, iteratedDeriv k (fun τ => ∑ j, c j * Ψ j τ) 0 =
      ∑ j, c j * iteratedDeriv k (Ψ j) 0 := by
    intro k
    have hc : ∀ j ∈ (Finset.univ : Finset (Fin r)),
        ContDiffAt ℂ k (fun τ => c j * Ψ j τ) 0 := fun j _ =>
      (analyticAt_const.mul (hΨ j)).contDiffAt
    rw [iteratedDeriv_fun_sum (f := fun j τ => c j * Ψ j τ) hc]
    exact Finset.sum_congr rfl fun j _ => iteratedDeriv_const_mul_field (c j) (Ψ j)
  have hFi : AnalyticAt ℂ (fun t => (F t)⁻¹) 0 := hF.inv hF0
  have hne : ∀ᶠ τ in 𝓝 (0 : ℂ), F τ ≠ 0 := hF.continuousAt.eventually_ne hF0
  have hh : h =ᶠ[𝓝 (0 : ℂ)] fun t => (∑ j, c j * Ψ j t) * (F t)⁻¹ := by
    filter_upwards [hev, hne] with τ h1 h2
    rw [h1, _root_.mul_assoc, mul_inv_cancel₀ h2, _root_.mul_one]
  have hha : AnalyticAt ℂ h 0 := (hP.mul hFi).congr hh.symm
  have hPe : (fun τ => ∑ j, c j * Ψ j τ) =ᶠ[𝓝 (0 : ℂ)] fun t => h t * F t := hev
  have hDPh : ∀ k : ℕ, ∑ j, c j * iteratedDeriv k (Ψ j) 0 =
      iteratedDeriv k (fun t => h t * F t) 0 := fun k => by
    rw [← hDP k]; exact hPe.iteratedDeriv_eq k
  have hDh : ∀ k : ℕ, iteratedDeriv k h 0 =
      iteratedDeriv k (fun t => (∑ j, c j * Ψ j t) * (F t)⁻¹) 0 := fun k =>
    hh.iteratedDeriv_eq k
  have back : (∀ k < i, ∑ j, c j * iteratedDeriv k (Ψ j) 0 = 0) →
      ∀ k < i, iteratedDeriv k h 0 = 0 := by
    intro hz k hk
    rw [hDh k]
    exact (jet_mul_first hP hFi i fun k hk => by rw [hDP k]; exact hz k hk).1 k hk
  refine ⟨⟨back, fun hz k hk => ?_⟩, fun hz => ?_⟩
  · rw [hDPh k]
    exact (jet_mul_first hha hF i hz).1 k hk
  · rw [hDPh i]
    exact (jet_mul_first hha hF i (back hz)).2
end GlobalTheory.CompanionTheory.Ar.JetLeib
