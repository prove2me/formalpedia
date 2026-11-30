-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Giv.chartSecond_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:22:28.47506+00:00
-- url     : https://prove2.me/submissions/503d556e-0110-457a-bb5f-055dc2142d2a

import Mathlib
import Definitions.hex_df.hex_65.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcChartParts
import Definitions.hex_48.hex_55.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcChart
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_9a.hex_a7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualStackedExceptionalChart
import Theorems.hex_7a.hex_48.Thm_GlobalTheory_CompanionTheory_Ar_Giv_chartScale_mul_second
import Theorems.hex_0c.hex_d0.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalChart_smul_mem_dual_eca768349be9
import Theorems.hex_9d.hex_bc.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_smul_mem_dual_e584c99b8d43


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Giv
open GroundTheory.Heights₂.Heights ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField Matrix
open GroundTheory.Heights₂.Heights.StackedExceptionalChart GroundTheory.Heights₂.Heights.StackedExceptionalFirstGeometric
noncomputable section
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
  {F F' : HermLattice K i}
namespace GlobalTheory.CompanionTheory.Ar.Giv
theorem _root_.solution (b : Module.Basis T ℤ (dualLattice F)) (b' : Module.Basis T ℤ (dualLattice F'))
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (v u : T) {P : 𝓞 K → Prop}
    (hP : ∀ ω, P ω → chartScale b' a v u ω = 0) {φ : dualLattice F}
    (hφ : (φ : Fin i → K) ∈ Submodule.span ℤ
      {ψ | ∃ c : 𝓞 K, P c ∧ ∃ χ ∈ dualLattice F, ψ = algebraMap (𝓞 K) K c • χ}) :
    chartSecond b b' a v u φ = 0 := by
  have hle : Submodule.span ℤ {ψ : Fin i → K | ∃ c : 𝓞 K, P c ∧ ∃ χ ∈ dualLattice F, ψ = algebraMap (𝓞 K) K c • χ} ≤
      Submodule.map (dualLattice F).subtype (LinearMap.ker (chartSecond b b' a v u).toIntLinearMap) := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨c, hc, χ, hχ, rfl⟩
    refine ⟨⟨_, smul_mem_dual F c hχ⟩, ?_, rfl⟩
    have h := chartScale_mul_second b b' hab v u c (φ := ⟨χ, hχ⟩) (φ' := ⟨_, smul_mem_dual F c hχ⟩) rfl
    rw [hP c hc, zero_mul] at h
    exact h.symm
  obtain ⟨x, hx, hxe⟩ := hle hφ
  have : x = φ := Subtype.ext hxe
  rw [← this]
  exact hx
end GlobalTheory.CompanionTheory.Ar.Giv
