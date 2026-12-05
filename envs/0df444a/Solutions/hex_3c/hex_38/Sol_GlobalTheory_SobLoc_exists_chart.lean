-- Prove2me | solution 1 for GlobalTheory.SobLoc.exists_chart
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:58:04.637891+00:00
-- url     : https://prove2.me/submissions/840b5d3b-137b-4d18-8ec9-c670bd8dbfde

import Mathlib
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_79.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsArchimedeanLiftUnitaryGroupProduct
import Definitions.hex_2a.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DifferentiableOneP
import Definitions.hex_1d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocallyCompactSecondCountableT2
import Definitions.hex_e3.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SobolevIteratedOneParameterSubgroups
import Definitions.hex_19.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SetIntegralLeOfExpandingStatement
import Definitions.hex_c2.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeMulSetIntegralImage2OfForallLeStatement
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryGroupSecondKindCoordinatesNearOneStatement
import Definitions.hex_ca.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SobolevIteratedOneParameterSubgroupsWordsStatement
import Definitions.hex_d0.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalSobolevInequalityAdelicUnitary
import Theorems.hex_a4.hex_52.Thm_GlobalTheory_SobLoc_adj_apply
import Theorems.hex_27.hex_72.Thm_GlobalTheory_SobLoc_adj_eq_neg_iff
import Theorems.hex_01.hex_0f.Thm_GlobalTheory_SobLoc_adj_mul_self
import Theorems.hex_d6.hex_47.Thm_GlobalTheory_SobLoc_exists_basis
import Theorems.hex_ef.hex_6f.Thm_GlobalTheory_SobLoc_exp_mem
import Theorems.hex_83.hex_cd.Thm_GlobalTheory_SobLoc_mulSingle_mem
import Theorems.hex_30.hex_b7.Thm_GlobalTheory_T_unitaryGroup_secondKind_coordinates_near_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Lev Formalism.IndefR.Datum Formalism.L2.Pj Formalism.IndefR.FWT Formalism.IndefR GlobalTheory.HolDict
open scoped TensorProduct InnerProductSpace ContDiff
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.SobLoc
variable {n : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
open scoped Matrix.Norms.Operator
theorem solution (Hm : ι → Mt n) (hH : ∀ τ, (Hm τ).IsHermitian) (hd : ∀ τ, (Hm τ).det ≠ 0) :
    ∃ (N : ℕ) (τs : Fin N → ι) (Xs : Fin N → Mt n) (s S K : ℝ) (W : Set (ι → Mt n)),
      (∀ i, Xs i ∈ lieH (Hm (τs i))) ∧ 0 < s ∧ 0 ≤ K ∧ W ∈ nhds (1 : ι → Mt n) ∧ ∀ x ∈ W, x ∈ UG Hm →
      ∃ f : (Fin N → ℝ) → (Fin N → ℝ),
        (∀ t ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s), ‖f t‖ ≤ S ∧
          (List.ofFn fun i => (Pi.mulSingle (τs i) (NormedSpace.exp (f t i • Xs i)) : ι → Mt n)).prod * x =
          (List.ofFn fun i => (Pi.mulSingle (τs i) (NormedSpace.exp (t i • Xs i)) : ι → Mt n)).prod) ∧
        ∀ t ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s),
          ∀ t' ∈ Set.pi Set.univ (fun _ : Fin N => Set.Icc (0 : ℝ) s), ‖t - t'‖ ≤ K * ‖f t - f t'‖ := by
  obtain ⟨N, τs, Xs, hX, hl, hs⟩ := exists_basis Hm
  have h1 := fun τ => Matrix.nonsing_inv_mul _ (hd τ).isUnit
  have h2 := fun τ => Matrix.mul_nonsing_inv _ (hd τ).isUnit
  obtain ⟨s, S, K, W, hs0, hK, hW, h⟩ := GlobalTheory.T.unitaryGroup_secondKind_coordinates_near_one (ι → Mt n) (adj Hm) N
    (fun i => Pi.single (τs i) (Xs i)) (fun i t => Pi.mulSingle (τs i) (NormedSpace.exp (t • Xs i)))
    (fun a => funext fun τ => by
      simp only [adj_apply, conjTranspose_mul, conjTranspose_conjTranspose, conjTranspose_nonsing_inv, (hH τ).eq]
      rw [← Matrix.mul_assoc, h1, Matrix.one_mul, Matrix.mul_assoc, h1, Matrix.mul_one])
    (fun a b => funext fun τ => by
      simp only [adj_apply, Pi.mul_apply, conjTranspose_mul, Matrix.mul_assoc]
      rw [← Matrix.mul_assoc (Hm τ), h2, Matrix.one_mul])
    (funext fun τ => by simp [adj_apply, h1])
    hl
    (fun i => (adj_eq_neg_iff hd _).2 fun τ => by
      by_cases c : τ = τs i
      · subst c
        rw [Pi.single_eq_same]
        exact hX i
      · rw [Pi.single_eq_of_ne c]
        show (0 : Mt n)ᴴ * Hm τ + Hm τ * 0 = 0
        simp)
    (fun X hX' => hs X ((adj_eq_neg_iff hd _).1 hX'))
    (fun i => ⟨by simp, by
      refine hasStrictDerivAt_pi.2 fun τ => ?_
      by_cases c : τ = τs i
      · subst c
        simp only [Pi.single_eq_same, Pi.mulSingle_eq_same]
        have h0 := hasStrictDerivAt_exp_smul_const (𝕂 := ℝ) (Xs i) (0 : ℝ)
        simp only [zero_smul, NormedSpace.exp_zero, one_mul] at h0
        exact h0
      · simp only [Pi.single_eq_of_ne c, Pi.mulSingle_eq_of_ne c]
        exact hasStrictDerivAt_const _ _,
      fun t => adj_mul_self hd (mulSingle_mem (exp_mem (hd _) (hX i) t))⟩)
  exact ⟨N, τs, Xs, s, S, K, W, hX, hs0, hK, hW, fun x hx hu =>
    h x hx (adj_mul_self hd hu).1 (adj_mul_self hd hu).2⟩
