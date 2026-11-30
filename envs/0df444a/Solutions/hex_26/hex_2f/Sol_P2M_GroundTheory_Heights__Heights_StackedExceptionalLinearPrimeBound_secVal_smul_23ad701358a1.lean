-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_smul_23ad701358a1
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T12:20:18.14203+00:00
-- url     : https://prove2.me/submissions/91ab3610-5c10-4c39-8eea-90e224a6a0b6

import Mathlib
import Definitions.hex_e0.hex_d1.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualStackedExcResidue
import Definitions.hex_70.hex_80.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_StatementsDualCotangentKer
import Definitions.hex_ea.hex_fb.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcGeoFirst
import Definitions.hex_cc.hex_9f.Def_GroundTheory_HeightsAndTheta_Heights_HeightKernels_PDualStackedExcLinPrimeLe
import Theorems.hex_3b.hex_81.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_mixed_mem_graph_0136985ffd1c
import Theorems.hex_63.hex_09.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_thetaHom_apply_68b83cac5cc5
import Theorems.hex_84.hex_0e.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_secVal_apply_b4b42e52ca4b
import Theorems.hex_bb.hex_2c.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalLinearPrimeBound_sum_repr_stacked_248f42ef1bd9
import Theorems.hex_69.hex_74.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_formCoord_smul_548684b34c2e
import Theorems.hex_6b.hex_44.Thm_P2M_GroundTheory_Heights__Heights_StackedExceptionalFirstGeometric_fstEmb_X_6d8526629de1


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
theorem _root_.solution {b : Module.Basis T ℤ (dualLattice F)} {b' : Module.Basis T ℤ (dualLattice F')}
    {a : T → ℤ} (hab : ∀ t, (b t : Fin i → K) = a t • (b' t : Fin i → K)) (hP : stackedBase b' a ≤ P) {c : T}
    (hc : graphFirst c ∉ P) (μ : 𝓞 K) (φ ψ : dualLattice F)
    (h : (ψ : Fin i → K) = algebraMap (𝓞 K) K μ • (φ : Fin i → K)) :
    secVal P b ψ = thetaHom hab hP hc μ * secVal P b φ := by
  apply mul_right_cancel₀ (toFrac_graphFirst_ne hc)
  have hform : formCoord (∑ s, (b.repr ψ s * a s) • (b' s : Fin i → K)) *
      formCoord (∑ s, (Pi.single c 1 : T → ℤ) s • (b' s : Fin i → K)) =
      formCoord (∑ s, (b.repr φ s * a s) • (b' s : Fin i → K)) *
        formCoord (∑ s, coef b' c μ s • (b' s : Fin i → K)) := by
    rw [sum_repr_stacked hab, sum_repr_stacked hab, sum_single_smul, coef_spec, h, formCoord_smul,
      formCoord_smul]
    ring
  have hq := toFrac_eq_of_sub_mem P (hP ((le_sup_left : stackedGraph b' a ≤ stackedBase b' a)
    (mixed_mem_graph a _ _ _ _ hform)))
  rw [map_mul, map_mul, linD_single, fstEmb_X, ← theta_mul hab hP hc μ _ (coef_spec b' c μ)] at hq
  rw [secVal_apply, secVal_apply, thetaHom_apply, hq]
  ring
end GroundTheory.Heights₂.Heights.StackedExceptionalLinearPrimeBound
