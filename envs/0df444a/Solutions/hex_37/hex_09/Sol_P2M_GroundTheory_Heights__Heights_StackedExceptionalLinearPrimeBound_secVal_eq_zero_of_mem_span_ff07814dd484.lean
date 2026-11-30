-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_eq_zero_of_mem_span_ff07814dd484
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T12:31:56.106993+00:00
-- url     : https://prove2.me/submissions/aeb6b4dd-bd76-46c9-9fa5-c34d89cd11f7

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe
import Theorems.hex_63.hex_09.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_thetaHom_apply_68b83cac5cc5
import Theorems.hex_e8.hex_e0.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_theta_eq_zero_3bcbddbe4301
import Theorems.hex_26.hex_2f.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_smul_23ad701358a1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights
open ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I2 ReciprocityTheory.ChartRestriction.G.AI.I4 MvPolynomial NumberField
noncomputable section
open GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
open StackedExceptionalFirstGeometric
set_option linter.unusedSectionVars false
variable {K : Type} [Field K] [NumberField K] {i : ℕ} {T : Type} [Fintype T] [DecidableEq T]
variable {F F' : HermLattice K i} {P : Ideal (MRing (stackedBlocks T))} [P.IsPrime]
namespace GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
theorem _root_.solution {b : Module.Basis T ℤ (dualLattice F)}
    {b' : Module.Basis T ℤ (dualLattice F')} {a : T → ℤ}
    (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (hP : stackedBase b' a ≤ P) {c : T}
    (hc : graphFirst c ∉ P) {k : Type} [Field k] (ρ : 𝓞 K →+* k)
    (hz : ∀ μ : 𝓞 K, ρ μ = 0 → algebraMap (𝓞 K) K μ • (b' c : Fin i → K) ∈ dualLattice F) {v : dualLattice F}
    (hv : v ∈ Submodule.span ℤ {v : dualLattice F | ∃ (μ : 𝓞 K) (φ : dualLattice F), ρ μ = 0 ∧
        (v : Fin i → K) = algebraMap (𝓞 K) K μ • (φ : Fin i → K)}) : secVal P b v = 0 := by
  have hle : Submodule.span ℤ {v : dualLattice F | ∃ (μ : 𝓞 K) (φ : dualLattice F), ρ μ = 0 ∧
      (v : Fin i → K) = algebraMap (𝓞 K) K μ • (φ : Fin i → K)} ≤ LinearMap.ker (secVal P b).toIntLinearMap := by
    refine Submodule.span_le.mpr fun v hv => ?_
    obtain ⟨μ, φ, hμ, hv⟩ := hv
    show secVal P b v = 0
    rw [secVal_smul hab hP hc μ φ v hv, thetaHom_apply, theta_eq_zero hab hP μ (hz μ hμ), zero_mul]
  exact hle hv
end GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
