-- Prove2me | solution 1 for DeGiorgi.weakProblem_exists
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T16:03:52.218485+00:00
-- url     : https://prove2.me/submissions/a49826d7-44b4-4574-99ca-6b48155bb7a0

import Definitions.hex_67.hex_64.Def_DeGiorgi_WeakFormulation_CoefficientOperator
import Mathlib.Analysis.InnerProductSpace.LaxMilgram
import Mathlib.Analysis.Normed.Operator.Extend
import Definitions.hex_03.hex_a7.Def_DeGiorgi_WeakFormulation_ExistenceTheory
import Theorems.hex_fc.hex_34.Thm_DeGiorgi_EllipticCoeff_ellipticityRatio_def
import Theorems.hex_d2.hex_21.Thm_DeGiorgi_HasWeakPartialDeriv_of_eLpNormApprox_p
import Theorems.hex_94.hex_eb.Thm_DeGiorgi_MemW01p_add
import Theorems.hex_12.hex_f6.Thm_DeGiorgi_MemW01p_memW1p
import Theorems.hex_51.hex_32.Thm_DeGiorgi_MemW01p_smul
import Theorems.hex_b6.hex_9b.Thm_DeGiorgi_MemW01p_sub
import Theorems.hex_30.hex_c9.Thm_DeGiorgi_MemW1pWitness_memW1p
import Theorems.hex_5b.hex_79.Thm_DeGiorgi_MemW1pWitness_weakGrad_memLp
import Theorems.hex_5b.hex_e7.Thm_DeGiorgi_NormalizedEllipticCoeff_lam_eq_one
import Theorems.hex_e8.hex_08.Thm_DeGiorgi_bilinFormOfCoeff_add_right
import Theorems.hex_40.hex_79.Thm_DeGiorgi_bilinFormOfCoeff_eq_left
import Theorems.hex_26.hex_21.Thm_DeGiorgi_bilinFormOfCoeff_eq_right
import Theorems.hex_c7.hex_19.Thm_DeGiorgi_bilinFormOfCoeff_smul_right
import Theorems.hex_10.hex_0f.Thm_DeGiorgi_bilinForm_bound
import Theorems.hex_03.hex_34.Thm_DeGiorgi_coeffBilinSubmodule_coercive
import Theorems.hex_0b.hex_26.Thm_DeGiorgi_coeffMulLpL_inner_gradLpOfWitness_eq_bilinFormOfCoeff
import Theorems.hex_17.hex_78.Thm_DeGiorgi_matMulE_apply
import Theorems.hex_25.hex_09.Thm_DeGiorgi_matMulE_ofLp
import Theorems.hex_c2.hex_9e.Thm_DeGiorgi_norm_gradLpOfWitness_eq
import Theorems.hex_c6.hex_ca.Thm_DeGiorgi_norm_smoothGradField_eq_smoothGradNorm
import Theorems.hex_e9.hex_02.Thm_DeGiorgi_norm_smoothGradToLp_eq
import Theorems.hex_84.hex_c2.Thm_DeGiorgi_smoothCompactSupport_L2_bound_on_bounded_ge_two
import Theorems.hex_d4.hex_6d.Thm_DeGiorgi_smoothFunToLp_add
import Theorems.hex_46.hex_5a.Thm_DeGiorgi_smoothFunToLp_smul
import Theorems.hex_84.hex_54.Thm_DeGiorgi_smoothFunToLp_sub
import Theorems.hex_4a.hex_fa.Thm_DeGiorgi_smoothGradToLp_add
import Theorems.hex_bb.hex_14.Thm_DeGiorgi_smoothGradToLp_smul
import Theorems.hex_95.hex_41.Thm_DeGiorgi_smoothGradToLp_sub
import Theorems.hex_95.hex_ba.Thm_DeGiorgi_smoothTest_memH01
import Theorems.hex_7f.hex_2c.Thm_DeGiorgi_tendsto_eLpNorm_vector_of_componentwise
import Theorems.hex_75.hex_16.Thm_P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827
attribute [local simp] DeGiorgi.EllipticCoeff.ellipticityRatio_def
attribute [local simp] DeGiorgi.NormalizedEllipticCoeff.lam_eq_one
attribute [local simp] DeGiorgi.matMulE_apply
attribute [local simp] DeGiorgi.matMulE_ofLp
attribute [local simp] P2M_DeGiorgi_NormalizedEllipticCoeff_ellipticityRatio_eq___d3dc786ae827



set_option autoImplicit false
noncomputable section
open MeasureTheory Filter
open scoped InnerProductSpace
open DeGiorgi
variable {d : ℕ} [NeZero d]
local notation "E" => AmbientSpace d
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000
namespace DeGiorgi
theorem _root_.solution
    {Ω : Set E}
    (hd : 2 ≤ d)
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω)
    (A : EllipticCoeff d Ω)
    (rhs : (E → ℝ) → ℝ)
    (hF_add : ∀ u v : E → ℝ, MemH01 u Ω → MemH01 v Ω →
      rhs (fun x => u x + v x) = rhs u + rhs v)
    (hF_smul : ∀ c : ℝ, ∀ u : E → ℝ, MemH01 u Ω →
      rhs (fun x => c * u x) = c * rhs u)
    (hF_bounded : ∃ C, 0 ≤ C ∧ ∀ v : E → ℝ, MemH01 v Ω →
      ∀ hwv : MemW1pWitness 2 v Ω,
      |rhs v| ≤ C *
        (∫ x, ‖hwv.weakGrad x‖ ^ (2 : ℝ) ∂(volume.restrict Ω)) ^ (1 / (2 : ℝ))) :
    ∃ u : E → ℝ, IsWeakSolution (d := d) ⟨Ω, hΩ, hΩ_bdd, A, rhs⟩ u := by
  classical
  let μ : Measure E := volume.restrict Ω
  let S : Submodule ℝ (MeasureTheory.Lp E 2 μ) := smoothGradSubmodule hΩ
  let H : Submodule ℝ (MeasureTheory.Lp E 2 μ) := S.topologicalClosure
  let e : S →ₗ[ℝ] H := Submodule.inclusion S.le_topologicalClosure
  obtain ⟨Cp, hCp_top, hPoinc⟩ := smoothCompactSupport_L2_bound_on_bounded_ge_two hd hΩ_bdd
  obtain ⟨C_rhs, hC_rhs_nonneg, hF_bound⟩ := hF_bounded
  let repFun : S → E → ℝ := fun g => Classical.choose g.2
  let repSmooth : ∀ g : S, IsSmoothTestOn Ω (repFun g) := by
    intro g
    exact Classical.choose (Classical.choose_spec g.2)
  have repEq : ∀ g : S, smoothGradToLp hΩ (repSmooth g) = (g : MeasureTheory.Lp E 2 μ) := by
    intro g
    exact Classical.choose_spec (Classical.choose_spec g.2)
  have smoothFunToLp_bound :
      ∀ {u : E → ℝ} (hu : IsSmoothTestOn Ω u),
        ‖smoothFunToLp hΩ hu‖ ≤ Cp.toReal * ‖smoothGradToLp hΩ hu‖ := by
    intro u hu
    have hgradNorm_memLp : MemLp (smoothGradNorm u) 2 μ := by
      have heq : smoothGradNorm u = fun x => ‖smoothGradField u x‖ :=
        funext fun x => (norm_smoothGradField_eq_smoothGradNorm (u := u) (x := x)).symm
      rw [heq]
      exact (smoothTestWitness hΩ hu).weakGrad_memLp.norm
    have hP :
        eLpNorm u 2 μ ≤ Cp * eLpNorm (smoothGradNorm u) 2 μ := by
      simpa [μ] using hPoinc hu.1 hu.2.1 hu.2.2
    have hleft_top : eLpNorm u 2 μ ≠ ⊤ :=
      (smoothTestWitness hΩ hu).memLp.eLpNorm_lt_top.ne
    have hright_top : Cp * eLpNorm (smoothGradNorm u) 2 μ ≠ ⊤ := by
      exact (ENNReal.mul_lt_top hCp_top hgradNorm_memLp.eLpNorm_lt_top).ne
    have hToReal :
        (eLpNorm u 2 μ).toReal ≤ (Cp * eLpNorm (smoothGradNorm u) 2 μ).toReal :=
      (ENNReal.toReal_le_toReal hleft_top hright_top).2 hP
    have hfunEq : ‖smoothFunToLp hΩ hu‖ = (eLpNorm u 2 μ).toReal := by
      rw [smoothFunToLp, Lp.norm_toLp]
    have hgradEq : ‖smoothGradToLp hΩ hu‖ = (eLpNorm (smoothGradNorm u) 2 μ).toReal := by
      have hgrad_memLp : MemLp (smoothGradField u) 2 μ :=
        (smoothTestWitness hΩ hu).weakGrad_memLp
      calc
        ‖smoothGradToLp hΩ hu‖ =
            (∫ x, ‖smoothGradField u x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
              simpa [μ] using (norm_smoothGradToLp_eq hΩ hu)
        _ = (eLpNorm (smoothGradField u) 2 μ).toReal := by
              symm
              rw [MeasureTheory.toReal_eLpNorm hgrad_memLp.aestronglyMeasurable]
              simpa using
                (MeasureTheory.lpNorm_eq_integral_norm_rpow_toReal
                  (μ := μ) (f := smoothGradField u) (p := (2 : ENNReal))
                  (by norm_num) (by simp) hgrad_memLp.aestronglyMeasurable)
        _ = (eLpNorm (smoothGradNorm u) 2 μ).toReal := by
          congr 1
          calc
            eLpNorm (smoothGradField u) 2 μ = eLpNorm (fun x => ‖smoothGradField u x‖) 2 μ := by
              symm
              exact eLpNorm_norm (μ := μ) (p := (2 : ENNReal)) (smoothGradField u)
            _ = eLpNorm (smoothGradNorm u) 2 μ := by
                  simp [norm_smoothGradField_eq_smoothGradNorm]
    rw [hfunEq, hgradEq]
    convert hToReal using 1
    rw [ENNReal.toReal_mul]
  have smoothFunToLp_eq_of_sameGrad :
      ∀ {u v : E → ℝ} (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v),
        smoothGradToLp hΩ hu = smoothGradToLp hΩ hv →
          smoothFunToLp hΩ hu = smoothFunToLp hΩ hv := by
    intro u v hu hv hgradEq
    have huv : IsSmoothTestOn Ω (fun x => u x - v x) := hu.sub hv
    have hgradZero : smoothGradToLp hΩ huv = 0 := by
      calc
        smoothGradToLp hΩ huv = smoothGradToLp hΩ hu - smoothGradToLp hΩ hv := by
          simpa using smoothGradToLp_sub hΩ hu hv
        _ = 0 := by rw [hgradEq, sub_self]
    have hfunZeroNorm : ‖smoothFunToLp hΩ huv‖ = 0 := by
      have hbound := smoothFunToLp_bound huv
      have hupper : ‖smoothFunToLp hΩ huv‖ ≤ 0 := by
        simpa [hgradZero] using hbound
      exact le_antisymm hupper (norm_nonneg _)
    have hfunZero : smoothFunToLp hΩ huv = 0 := norm_eq_zero.mp hfunZeroNorm
    have hsub :
        smoothFunToLp hΩ huv = smoothFunToLp hΩ hu - smoothFunToLp hΩ hv := by
      simpa using smoothFunToLp_sub hΩ hu hv
    rw [hsub] at hfunZero
    exact sub_eq_zero.mp hfunZero
  have rhs_eq_of_sameGrad :
      ∀ {u v : E → ℝ} (hu : IsSmoothTestOn Ω u) (hv : IsSmoothTestOn Ω v),
        smoothGradToLp hΩ hu = smoothGradToLp hΩ hv →
          rhs u = rhs v := by
    intro u v hu hv hgradEq
    have hu0 : MemH01 u Ω := smoothTest_memH01 hΩ hu
    have hv0 : MemH01 v Ω := smoothTest_memH01 hΩ hv
    have huv : IsSmoothTestOn Ω (fun x => u x - v x) := hu.sub hv
    have huv0 : MemH01 (fun x => u x - v x) Ω := smoothTest_memH01 hΩ huv
    let hwuv : MemW1pWitness 2 (fun x => u x - v x) Ω := smoothTestWitness hΩ huv
    have hgradZero : smoothGradToLp hΩ huv = 0 := by
      calc
        smoothGradToLp hΩ huv = smoothGradToLp hΩ hu - smoothGradToLp hΩ hv := by
          simpa using smoothGradToLp_sub hΩ hu hv
        _ = 0 := by rw [hgradEq, sub_self]
    have hseminormZero :
        (∫ x, ‖hwuv.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) = 0 := by
      have hgradZero' : gradLpOfWitness hwuv = 0 := by
        simpa [hwuv, smoothGradToLp] using hgradZero
      have hnormZero : ‖gradLpOfWitness hwuv‖ = 0 := by
        rw [hgradZero']
        simp
      have hseminormEq := norm_gradLpOfWitness_eq hwuv
      rw [hnormZero] at hseminormEq
      simpa [μ] using hseminormEq.symm
    have hbound := hF_bound (fun x => u x - v x) huv0 hwuv
    have hrhsZero : rhs (fun x => u x - v x) = 0 := by
      have habsZero : |rhs (fun x => u x - v x)| = 0 := by
        have hupper : |rhs (fun x => u x - v x)| ≤ 0 := by
          calc
            |rhs (fun x => u x - v x)| ≤
                C_rhs * (∫ x, ‖hwuv.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := hbound
            _ = 0 := by rw [hseminormZero]; ring
        exact le_antisymm hupper (abs_nonneg _)
      exact abs_eq_zero.mp habsZero
    have hvNeg0 : MemH01 (fun x => (-1) * v x) Ω := by
      simpa [Pi.smul_apply, smul_eq_mul] using (MemW01p.smul (-1) hv0)
    have hsubEq : rhs (fun x => u x - v x) = rhs u - rhs v := by
      calc
        rhs (fun x => u x - v x) = rhs (fun x => u x + (-1) * v x) := by
          congr
          ext x
          ring
        _ = rhs u + rhs (fun x => (-1) * v x) := hF_add u (fun x => (-1) * v x) hu0 hvNeg0
        _ = rhs u + (-1) * rhs v := by rw [hF_smul (-1) v hv0]
        _ = rhs u - rhs v := by ring
    rw [hsubEq] at hrhsZero
    linarith
  let L0 : S →ₗ[ℝ] ℝ := {
    toFun := fun g => rhs (repFun g)
    map_add' := by
      intro g h
      have hEq :
          rhs (repFun (g + h)) = rhs (fun x => repFun g x + repFun h x) := by
        apply rhs_eq_of_sameGrad (repSmooth (g + h)) ((repSmooth g).add (repSmooth h))
        calc
          smoothGradToLp hΩ (repSmooth (g + h)) = (g + h : S) := repEq (g + h)
          _ = (g : MeasureTheory.Lp E 2 μ) + (h : MeasureTheory.Lp E 2 μ) := by rfl
          _ = smoothGradToLp hΩ (repSmooth g) + smoothGradToLp hΩ (repSmooth h) := by
                rw [repEq g, repEq h]
          _ = smoothGradToLp hΩ ((repSmooth g).add (repSmooth h)) := by
                symm
                exact smoothGradToLp_add hΩ (repSmooth g) (repSmooth h)
      rw [hEq, hF_add (repFun g) (repFun h)
        (smoothTest_memH01 hΩ (repSmooth g))
        (smoothTest_memH01 hΩ (repSmooth h))]
    map_smul' := by
      intro c g
      have hEq :
          rhs (repFun (c • g)) = rhs (fun x => c * repFun g x) := by
        apply rhs_eq_of_sameGrad (repSmooth (c • g)) ((repSmooth g).smul c)
        calc
          smoothGradToLp hΩ (repSmooth (c • g)) = (c • g : S) := repEq (c • g)
          _ = c • (g : MeasureTheory.Lp E 2 μ) := by rfl
          _ = c • smoothGradToLp hΩ (repSmooth g) := by rw [repEq g]
          _ = smoothGradToLp hΩ ((repSmooth g).smul c) := by
                symm
                exact smoothGradToLp_smul hΩ c (repSmooth g)
      calc
        rhs (repFun (c • g)) = rhs (fun x => c * repFun g x) := hEq
        _ = c * rhs (repFun g) := hF_smul c (repFun g) (smoothTest_memH01 hΩ (repSmooth g))
        _ = (RingHom.id ℝ) c • rhs (repFun g) := by simp [smul_eq_mul] }
  have hL0_bound : ∃ C, ∀ g : S, ‖L0 g‖ ≤ C * ‖e g‖ := by
    refine ⟨C_rhs, ?_⟩
    intro g
    let hwg : MemW1pWitness 2 (repFun g) Ω := smoothTestWitness hΩ (repSmooth g)
    calc
      ‖L0 g‖ = |rhs (repFun g)| := by rfl
      _ ≤ C_rhs * (∫ x, ‖hwg.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)) := by
            exact hF_bound (repFun g) (smoothTest_memH01 hΩ (repSmooth g)) hwg
      _ = C_rhs * ‖gradLpOfWitness hwg‖ := by rw [norm_gradLpOfWitness_eq hwg]
      _ = C_rhs * ‖smoothGradToLp hΩ (repSmooth g)‖ := by rfl
      _ = C_rhs * ‖(g : MeasureTheory.Lp E 2 μ)‖ := by rw [repEq g]
      _ = C_rhs * ‖g‖ := by rfl
      _ = C_rhs * ‖e g‖ := by simp [e]
  have hDense : DenseRange e := by
    have hsub : (S : Set (MeasureTheory.Lp E 2 μ)) ⊆ (H : Set (MeasureTheory.Lp E 2 μ)) :=
      Submodule.le_topologicalClosure S
    have hDenseInclusion : DenseRange (Set.inclusion hsub) := by
      rw [denseRange_inclusion_iff]
      intro x hx
      simpa [H, Submodule.topologicalClosure_coe] using hx
    exact hDenseInclusion
  let U0 : S →ₗ[ℝ] MeasureTheory.Lp ℝ 2 μ := {
    toFun := fun g => smoothFunToLp hΩ (repSmooth g)
    map_add' := by
      intro g h
      have hEq :
          smoothFunToLp hΩ (repSmooth (g + h)) =
            smoothFunToLp hΩ ((repSmooth g).add (repSmooth h)) := by
        apply smoothFunToLp_eq_of_sameGrad (repSmooth (g + h)) ((repSmooth g).add (repSmooth h))
        calc
          smoothGradToLp hΩ (repSmooth (g + h)) = (g + h : S) := repEq (g + h)
          _ = (g : MeasureTheory.Lp E 2 μ) + (h : MeasureTheory.Lp E 2 μ) := by rfl
          _ = smoothGradToLp hΩ (repSmooth g) + smoothGradToLp hΩ (repSmooth h) := by
                rw [repEq g, repEq h]
          _ = smoothGradToLp hΩ ((repSmooth g).add (repSmooth h)) := by
                symm
                exact smoothGradToLp_add hΩ (repSmooth g) (repSmooth h)
      rw [hEq, smoothFunToLp_add hΩ (repSmooth g) (repSmooth h)]
    map_smul' := by
      intro c g
      have hEq :
          smoothFunToLp hΩ (repSmooth (c • g)) =
            smoothFunToLp hΩ ((repSmooth g).smul c) := by
        apply smoothFunToLp_eq_of_sameGrad (repSmooth (c • g)) ((repSmooth g).smul c)
        calc
          smoothGradToLp hΩ (repSmooth (c • g)) = (c • g : S) := repEq (c • g)
          _ = c • (g : MeasureTheory.Lp E 2 μ) := by rfl
          _ = c • smoothGradToLp hΩ (repSmooth g) := by rw [repEq g]
          _ = smoothGradToLp hΩ ((repSmooth g).smul c) := by
                symm
                exact smoothGradToLp_smul hΩ c (repSmooth g)
      calc
        smoothFunToLp hΩ (repSmooth (c • g)) =
            smoothFunToLp hΩ ((repSmooth g).smul c) := hEq
        _ = c • smoothFunToLp hΩ (repSmooth g) := smoothFunToLp_smul hΩ c (repSmooth g)
        _ = (RingHom.id ℝ) c • smoothFunToLp hΩ (repSmooth g) := by simp }
  have hU0_bound : ∃ C, ∀ g : S, ‖U0 g‖ ≤ C * ‖e g‖ := by
    refine ⟨Cp.toReal, ?_⟩
    intro g
    calc
      ‖U0 g‖ = ‖smoothFunToLp hΩ (repSmooth g)‖ := by rfl
      _ ≤ Cp.toReal * ‖smoothGradToLp hΩ (repSmooth g)‖ := by
            exact smoothFunToLp_bound (repSmooth g)
      _ = Cp.toReal * ‖(g : MeasureTheory.Lp E 2 μ)‖ := by rw [repEq g]
      _ = Cp.toReal * ‖g‖ := by rfl
      _ = Cp.toReal * ‖e g‖ := by simp [e]
  let L : H →L[ℝ] ℝ := L0.extendOfNorm e
  let U : H →L[ℝ] MeasureTheory.Lp ℝ 2 μ := U0.extendOfNorm e
  have hL_eq : ∀ g : S, L (e g) = L0 g := by
    intro g
    exact LinearMap.extendOfNorm_eq hDense hL0_bound g
  have hU_eq : ∀ g : S, U (e g) = U0 g := by
    intro g
    exact LinearMap.extendOfNorm_eq hDense hU0_bound g
  have hcoercive : IsCoercive (coeffBilinSubmodule A H) := coeffBilinSubmodule_coercive A H
  have hComplete : CompleteSpace H := by
    simpa [H] using (Submodule.topologicalClosure.completeSpace (U := S))
  let fvec : H := by
    exact (@InnerProductSpace.toDual ℝ H _ _ _ hComplete).symm L
  let gsol : H := by
    exact (@IsCoercive.continuousLinearEquivOfBilin H _ _ hComplete _ hcoercive).symm fvec
  let Gsol : MeasureTheory.Lp E 2 μ := gsol
  have hLM :
      ∀ w : H, coeffBilinSubmodule A H gsol w = L w := by
    intro w
    calc
      coeffBilinSubmodule A H gsol w =
          ⟪(@IsCoercive.continuousLinearEquivOfBilin H _ _ hComplete _ hcoercive) gsol, w⟫_ℝ := by
            symm
            exact @IsCoercive.continuousLinearEquivOfBilin_apply H _ _ hComplete
              _ hcoercive gsol w
      _ = ⟪fvec, w⟫_ℝ := by simp [gsol]
      _ = L w := by
            change ⟪(@InnerProductSpace.toDual ℝ H _ _ _ hComplete).symm L, w⟫_ℝ = L w
            exact @InnerProductSpace.toDual_symm_apply ℝ H _ _ _ hComplete (x := w) (y := L)
  have hgsol_mem :
      (gsol : MeasureTheory.Lp E 2 μ) ∈ closure (S : Set (MeasureTheory.Lp E 2 μ)) := by
    change (gsol : MeasureTheory.Lp E 2 μ) ∈ (H : Set (MeasureTheory.Lp E 2 μ))
    exact gsol.2
  rw [mem_closure_iff_seq_limit] at hgsol_mem
  rcases hgsol_mem with ⟨Gseq, hGseq_mem, hGseq_tendsto⟩
  let ψ : ℕ → E → ℝ := fun n => repFun ⟨Gseq n, hGseq_mem n⟩
  let hψ : ∀ n : ℕ, IsSmoothTestOn Ω (ψ n) := fun n => repSmooth ⟨Gseq n, hGseq_mem n⟩
  have hψ_eq : ∀ n : ℕ, smoothGradToLp hΩ (hψ n) = Gseq n := by
    intro n
    exact repEq ⟨Gseq n, hGseq_mem n⟩
  let Gbar : ℕ → H := fun n => e ⟨Gseq n, hGseq_mem n⟩
  have hGbar_tendsto : Tendsto Gbar atTop (nhds gsol) := by
    rw [tendsto_subtype_rng]
    simpa [Gbar, e] using hGseq_tendsto
  let uLp : MeasureTheory.Lp ℝ 2 μ := U gsol
  let u : E → ℝ := uLp
  have hu_memLp : MemLp u 2 μ := Lp.memLp uLp
  have hu_toLp : hu_memLp.toLp u = uLp := by
    change hu_memLp.toLp (uLp : E → ℝ) = uLp
    exact Lp.toLp_coeFn uLp hu_memLp
  have hU_tendsto : Tendsto (fun n => U (Gbar n)) atTop (nhds uLp) := by
    exact (U.continuous.continuousAt).tendsto.comp hGbar_tendsto
  have hψLp_tendsto : Tendsto (fun n => smoothFunToLp hΩ (hψ n)) atTop (nhds uLp) := by
    refine Tendsto.congr' (Filter.Eventually.of_forall ?_) hU_tendsto
    intro n
    exact hU_eq ⟨Gseq n, hGseq_mem n⟩
  letI : Fact (1 ≤ (2 : ENNReal)) := ⟨by norm_num⟩
  have hψ_fun_tendsto :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - u x) 2 μ) atTop (nhds 0) := by
    have hψLp_tendsto' :
        Tendsto
          (fun n => ((smoothTestWitness hΩ (hψ n)).memLp).toLp (ψ n))
          atTop (nhds (hu_memLp.toLp u)) := by
      simpa [smoothFunToLp, hu_toLp] using hψLp_tendsto
    exact
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := ψ)
        (f_ℒp := fun n => (smoothTestWitness hΩ (hψ n)).memLp)
        (f_lim := u) (f_lim_ℒp := hu_memLp)).1 hψLp_tendsto'
  have hgradLp_tendsto :
      Tendsto (fun n => smoothGradToLp hΩ (hψ n))
        atTop (nhds Gsol) := by
    refine Tendsto.congr' (Filter.Eventually.of_forall fun n => (hψ_eq n).symm) ?_
    simpa [Gsol] using hGseq_tendsto
  have hgrad_vec_tendsto :
      Tendsto
        (fun n => eLpNorm (fun x => (smoothTestWitness hΩ (hψ n)).weakGrad x - Gsol x) 2 μ)
        atTop (nhds 0) := by
    have hgradLp_tendsto' :
        Tendsto
          (fun n => ((smoothTestWitness hΩ (hψ n)).weakGrad_memLp).toLp
            ((smoothTestWitness hΩ (hψ n)).weakGrad))
          atTop (nhds ((Lp.memLp Gsol).toLp Gsol)) := by
      simpa [smoothGradToLp, gradLpOfWitness] using hgradLp_tendsto
    exact
      (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := fun n => (smoothTestWitness hΩ (hψ n)).weakGrad)
        (f_ℒp := fun n => (smoothTestWitness hΩ (hψ n)).weakGrad_memLp)
        (f_lim := Gsol) (f_lim_ℒp := Lp.memLp Gsol)).1
        hgradLp_tendsto'
  have hgsol_comp_memLp : ∀ i : Fin d, MemLp (fun x => Gsol x i) 2 μ := by
    intro i
    exact (Lp.memLp Gsol).eval_piLp i
  have hψ_grad_comp_memLp :
      ∀ n : ℕ, ∀ i : Fin d,
        MemLp
          (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i)
          2 μ := by
    intro n i
    simpa [Pi.sub_def, μ, PiLp.toLp_apply] using
      ((smoothTestWitness hΩ (hψ n)).weakGrad_component_memLp i).sub (hgsol_comp_memLp i)
  have hgrad_comp_tendsto :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i)
              2 μ)
          atTop (nhds 0) := by
    intro i
    have hupper :
        ∀ n,
          eLpNorm
              (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i)
              2 μ ≤
            eLpNorm (fun x => (smoothTestWitness hΩ (hψ n)).weakGrad x - Gsol x) 2 μ := by
      intro n
      exact eLpNorm_mono_ae <|
        Filter.Eventually.of_forall fun x => by
          simpa [PiLp.toLp_apply] using
            (PiLp.norm_apply_le ((smoothTestWitness hΩ (hψ n)).weakGrad x - Gsol x) i)
    exact
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hgrad_vec_tendsto
        (fun _ => bot_le) hupper
  have hu_memLp' : MemLp u (ENNReal.ofReal 2) (volume.restrict Ω) := by
    simpa using hu_memLp
  have hgsol_comp_memLp' :
      ∀ i : Fin d, MemLp (fun x => Gsol x i) (ENNReal.ofReal 2) (volume.restrict Ω) := by
    intro i
    simpa using hgsol_comp_memLp i
  have hψ_fun_memLp' :
      ∀ n, MemLp (fun x => ψ n x - u x) (ENNReal.ofReal 2) (volume.restrict Ω) := by
    intro n
    simpa [Pi.sub_def] using ((smoothTestWitness hΩ (hψ n)).memLp).sub hu_memLp
  have hψ_fun_tendsto' :
      Tendsto (fun n => eLpNorm (fun x => ψ n x - u x) (ENNReal.ofReal 2) (volume.restrict Ω))
        atTop (nhds 0) := by
    simpa using hψ_fun_tendsto
  have hψ_grad_comp_memLp' :
      ∀ n : ℕ, ∀ i : Fin d,
        MemLp
          (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i)
          (ENNReal.ofReal 2) (volume.restrict Ω) := by
    intro n i
    simpa using hψ_grad_comp_memLp n i
  have hgrad_comp_tendsto' :
      ∀ i : Fin d,
        Tendsto
          (fun n =>
            eLpNorm
              (fun x => ((smoothTestWitness hΩ (hψ n)).weakGrad x).ofLp i - Gsol x i)
              (ENNReal.ofReal 2) (volume.restrict Ω))
          atTop (nhds 0) := by
    intro i
    simpa using hgrad_comp_tendsto i
  have hu_isWeakGrad : ∀ i : Fin d, HasWeakPartialDeriv i (fun x => Gsol x i) u Ω := by
    intro i
    exact HasWeakPartialDeriv.of_eLpNormApprox_p hΩ (p := 2) (by norm_num)
      hu_memLp' (hgsol_comp_memLp' i)
      (fun n => (smoothTestWitness hΩ (hψ n)).isWeakGrad i)
      hψ_fun_memLp'
      hψ_fun_tendsto'
      (fun n => hψ_grad_comp_memLp' n i)
      (hgrad_comp_tendsto' i)
  let hwu : MemW1pWitness 2 u Ω := {
    memLp := hu_memLp
    weakGrad := fun x => WithLp.toLp 2 fun i => Gsol x i
    weakGrad_component_memLp := hgsol_comp_memLp
    isWeakGrad := hu_isWeakGrad }
  have hwu_gradEq : gradLpOfWitness hwu = Gsol := by
    have hgrad_ae :
        hwu.weakGrad =ᵐ[μ] fun x => Gsol x := by
      filter_upwards with x
      change WithLp.toLp 2 (WithLp.ofLp (Gsol x)) = Gsol x
      exact WithLp.toLp_ofLp (p := 2) (x := Gsol x)
    calc
      gradLpOfWitness hwu =
          (Lp.memLp Gsol).toLp (fun x => Gsol x) := by
            simpa [gradLpOfWitness] using
              (MemLp.toLp_congr hwu.weakGrad_memLp (Lp.memLp Gsol)
                hgrad_ae)
      _ = Gsol := by
            exact Lp.toLp_coeFn _ _
  have hu0 : MemH01 u Ω := by
    refine ⟨hwu.memW1p, ⟨hwu, ψ, ?_, ?_, ?_, ?_, ?_⟩⟩
    · intro n
      exact (hψ n).1
    · intro n
      exact (hψ n).2.1
    · intro n
      exact (hψ n).2.2
    · simpa [μ] using hψ_fun_tendsto
    · intro i
      simpa [μ, hwu, smoothTestWitness, smoothGradField, PiLp.toLp_apply] using hgrad_comp_tendsto i
  have hsmooth_eq :
      ∀ {φ : E → ℝ} (hφ : IsSmoothTestOn Ω φ),
        bilinFormOfCoeff A hwu (smoothTestWitness hΩ hφ) = rhs φ := by
    intro φ hφ
    let gφS : S := ⟨smoothGradToLp hΩ hφ, ⟨φ, hφ, rfl⟩⟩
    let gφH : H := e gφS
    have hφ_gradEq :
        H.subtypeL gφH = gradLpOfWitness (smoothTestWitness hΩ hφ) := by
      simp [gφH, gφS, e, smoothGradToLp]
    calc
      bilinFormOfCoeff A hwu (smoothTestWitness hΩ hφ)
          = coeffBilinSubmodule A H gsol gφH := by
              calc
                bilinFormOfCoeff A hwu (smoothTestWitness hΩ hφ) =
                    ⟪coeffMulLpL A (gradLpOfWitness hwu),
                      gradLpOfWitness (smoothTestWitness hΩ hφ)⟫_ℝ := by
                        symm
                        exact coeffMulLpL_inner_gradLpOfWitness_eq_bilinFormOfCoeff A hwu
                          (smoothTestWitness hΩ hφ)
                _ = ⟪coeffMulLpL A Gsol, H.subtypeL gφH⟫_ℝ := by
                      rw [hwu_gradEq, hφ_gradEq]
                _ = ⟪coeffMulLpL A (H.subtypeL gsol), H.subtypeL gφH⟫_ℝ := by
                      rfl
                _ = coeffBilinSubmodule A H gsol gφH := by rfl
      _ = L gφH := hLM gφH
      _ = L0 gφS := by simpa [gφH] using hL_eq gφS
      _ = rhs φ := by
            apply rhs_eq_of_sameGrad (repSmooth gφS) hφ
            calc
              smoothGradToLp hΩ (repSmooth gφS) = (gφS : MeasureTheory.Lp E 2 μ) := repEq gφS
              _ = smoothGradToLp hΩ hφ := by rfl
  refine ⟨u, hu0, ?_⟩
  intro hwu' v hv0 hv
  have hv0_all := hv0
  rcases hv0 with ⟨_hv_mem, hvw, φ, hφ_smooth, hφ_cpt, hφ_sub, hφ_fun, hφ_grad⟩
  let hφtest : ∀ n : ℕ, IsSmoothTestOn Ω (φ n) := fun n =>
    ⟨hφ_smooth n, hφ_cpt n, hφ_sub n⟩
  let hφw : ∀ n : ℕ, MemW1pWitness 2 (φ n) Ω := fun n => smoothTestWitness hΩ (hφtest n)
  let haddiff : ∀ n : ℕ, MemW1pWitness 2 (fun x => φ n x + (-1) * v x) Ω := fun n =>
    (hφw n).add (hvw.smul (-1))
  let hdiff : ∀ n : ℕ, MemW1pWitness 2 (fun x => φ n x - v x) Ω := fun n => {
    memLp := by
      simpa [sub_eq_add_neg, Pi.smul_apply] using (haddiff n).memLp
    weakGrad := (haddiff n).weakGrad
    weakGrad_component_memLp := by
      intro i
      simpa [sub_eq_add_neg, Pi.smul_apply] using (haddiff n).weakGrad_component_memLp i
    isWeakGrad := by
      intro i
      simpa [sub_eq_add_neg, Pi.smul_apply] using (haddiff n).isWeakGrad i }
  have hgradDiffVec_tendsto :
      Tendsto (fun n => eLpNorm (fun x => smoothGradField (φ n) x - hvw.weakGrad x) 2 μ)
        atTop (nhds 0) := by
    exact tendsto_eLpNorm_vector_of_componentwise
      (fun n i => by
        simpa [Pi.sub_def, hφw, smoothTestWitness, smoothGradField, PiLp.toLp_apply] using
          ((hφw n).weakGrad_component_memLp i).sub (hvw.weakGrad_component_memLp i))
      (fun i => by
        simpa [μ, smoothGradField, PiLp.toLp_apply] using hφ_grad i)
  have hdiff_grad_tendsto :
      Tendsto (fun n => gradLpOfWitness (hdiff n)) atTop (nhds 0) := by
    let h0_mem : MemLp (fun _ : E => (0 : E)) 2 μ := MeasureTheory.MemLp.zero'
    have hgradDiffVec_tendsto_add :
        Tendsto (fun n => eLpNorm (fun x => (haddiff n).weakGrad x) 2 μ)
          atTop (nhds 0) := by
      refine Tendsto.congr' (Filter.Eventually.of_forall ?_) hgradDiffVec_tendsto
      intro n
      have hweak_eq :
          (fun x => (haddiff n).weakGrad x) =
            fun x => smoothGradField (φ n) x - hvw.weakGrad x := by
        funext x
        simp [haddiff, hφw, smoothTestWitness, smoothGradField, MemW1pWitness.add,
          MemW1pWitness.smul, sub_eq_add_neg]
      simp [hweak_eq]
    have hgradDiffVec_tendsto_add' :
        Tendsto (fun n => eLpNorm (fun x => (haddiff n).weakGrad x - (0 : E)) 2 μ)
          atTop (nhds 0) := by
      simpa [sub_eq_add_neg] using hgradDiffVec_tendsto_add
    have hLp_tendsto_add :
        Tendsto
          (fun n => ((haddiff n).weakGrad_memLp).toLp ((haddiff n).weakGrad))
          atTop (nhds (h0_mem.toLp (fun _ : E => (0 : E)))) := by
      exact
        (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' (f := fun n => (haddiff n).weakGrad)
          (f_ℒp := fun n => (haddiff n).weakGrad_memLp)
          (f_lim := fun _ : E => (0 : E)) (f_lim_ℒp := h0_mem)).2 <| by
            exact hgradDiffVec_tendsto_add'
    have h0 : h0_mem.toLp (fun _ : E => (0 : E)) = 0 := MemLp.toLp_zero h0_mem
    simpa [hdiff, gradLpOfWitness, h0] using hLp_tendsto_add
  have hdiff_seminorm_tendsto :
      Tendsto
        (fun n => (∫ x, ‖(hdiff n).weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ)))
        atTop (nhds 0) := by
    have hnorm_tendsto :
        Tendsto (fun n => ‖gradLpOfWitness (hdiff n)‖) atTop (nhds 0) := by
      simpa [Function.comp_def] using ((continuous_norm.tendsto (0 : MeasureTheory.Lp E 2 μ)).comp hdiff_grad_tendsto)
    refine Tendsto.congr' (Filter.Eventually.of_forall ?_) hnorm_tendsto
    intro n
    exact norm_gradLpOfWitness_eq (hdiff n)
  let seminormDiff : ℕ → ℝ := fun n =>
    (∫ x, ‖(hdiff n).weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
  have hseminormDiff_nonneg : ∀ n, 0 ≤ seminormDiff n := by
    intro n
    positivity
  have hrhsDiff_tendsto :
      Tendsto (fun n => rhs (φ n) - rhs v) atTop (nhds 0) := by
    have hbound_n :
        ∀ n, |rhs (φ n) - rhs v| ≤ C_rhs * seminormDiff n := by
      intro n
      have hφ0n : MemH01 (φ n) Ω := smoothTest_memH01 hΩ (hφtest n)
      have hvNeg0 : MemH01 (fun x => (-1) * v x) Ω := by
        simpa [Pi.smul_apply, smul_eq_mul] using (MemW01p.smul (-1) hv0_all)
      have hsub0n : MemH01 (fun x => φ n x - v x) Ω := MemW01p.sub hφ0n hv0_all
      have hsubEq : rhs (fun x => φ n x - v x) = rhs (φ n) - rhs v := by
        calc
          rhs (fun x => φ n x - v x) = rhs (fun x => φ n x + (-1) * v x) := by
            congr
            ext x
            ring
          _ = rhs (φ n) + rhs (fun x => (-1) * v x) := hF_add (φ n) (fun x => (-1) * v x) hφ0n hvNeg0
          _ = rhs (φ n) + (-1) * rhs v := by rw [hF_smul (-1) v hv0_all]
          _ = rhs (φ n) - rhs v := by ring
      have hbound := hF_bound (fun x => φ n x - v x) hsub0n (hdiff n)
      rw [hsubEq] at hbound
      simpa [seminormDiff, μ] using hbound
    have hupper :
        Tendsto (fun n => C_rhs * seminormDiff n) atTop (nhds 0) := by
      simpa [seminormDiff] using Tendsto.const_mul C_rhs hdiff_seminorm_tendsto
    have habs :
        Tendsto (fun n => |rhs (φ n) - rhs v|) atTop (nhds 0) :=
      squeeze_zero (fun n => abs_nonneg _) hbound_n hupper
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  let seminormU : ℝ :=
    (∫ x, ‖hwu.weakGrad x‖ ^ (2 : ℝ) ∂μ) ^ (1 / (2 : ℝ))
  have hbilinDiff_tendsto :
      Tendsto
        (fun n => bilinFormOfCoeff A hwu (hφw n) - bilinFormOfCoeff A hwu hvw)
        atTop (nhds 0) := by
    have hbound_n :
        ∀ n,
          |bilinFormOfCoeff A hwu (hφw n) - bilinFormOfCoeff A hwu hvw|
            ≤ A.Λ * seminormU * seminormDiff n := by
      intro n
      have hsplit :
          bilinFormOfCoeff A hwu (hdiff n) =
            bilinFormOfCoeff A hwu (hφw n) - bilinFormOfCoeff A hwu hvw := by
        calc
          bilinFormOfCoeff A hwu (hdiff n)
              = bilinFormOfCoeff A hwu (haddiff n) := by
                  unfold bilinFormOfCoeff
                  apply integral_congr_ae
                  filter_upwards with x
                  simp [bilinFormIntegrandOfCoeff, hdiff, haddiff]
          _ = bilinFormOfCoeff A hwu (hφw n) + bilinFormOfCoeff A hwu (hvw.smul (-1)) := by
                  rw [show haddiff n = (hφw n).add (hvw.smul (-1)) by simp [haddiff]]
                  rw [bilinFormOfCoeff_add_right A hwu (hφw n) (hvw.smul (-1))]
          _ = bilinFormOfCoeff A hwu (hφw n) + (-1) * bilinFormOfCoeff A hwu hvw := by
                rw [bilinFormOfCoeff_smul_right (-1) A hwu hvw]
          _ = bilinFormOfCoeff A hwu (hφw n) - bilinFormOfCoeff A hwu hvw := by
                ring
      have hbound := bilinForm_bound A hwu (hdiff n)
      rw [hsplit] at hbound
      simpa [seminormU, seminormDiff, μ, mul_assoc] using hbound
    have hupper :
        Tendsto (fun n => A.Λ * seminormU * seminormDiff n) atTop (nhds 0) := by
      simpa [seminormU, seminormDiff, mul_assoc] using
        Tendsto.const_mul (A.Λ * seminormU) hdiff_seminorm_tendsto
    have habs :
        Tendsto
          (fun n => |bilinFormOfCoeff A hwu (hφw n) - bilinFormOfCoeff A hwu hvw|)
          atTop (nhds 0) :=
      squeeze_zero (fun n => abs_nonneg _) hbound_n hupper
    exact (tendsto_zero_iff_abs_tendsto_zero _).2 habs
  have hLhs_tendsto :
      Tendsto (fun n => bilinFormOfCoeff A hwu (hφw n))
        atTop (nhds (bilinFormOfCoeff A hwu hvw)) := by
    convert hbilinDiff_tendsto.add tendsto_const_nhds using 1
    · ext n
      ring_nf
    · ring_nf
  have hRhs_tendsto :
      Tendsto (fun n => rhs (φ n)) atTop (nhds (rhs v)) := by
    convert hrhsDiff_tendsto.add tendsto_const_nhds using 1
    · ext n
      ring_nf
    · ring_nf
  have hEq_tendsto :
      Tendsto (fun n => bilinFormOfCoeff A hwu (hφw n)) atTop (nhds (rhs v)) := by
    refine Tendsto.congr' (Filter.Eventually.of_forall ?_) hRhs_tendsto
    intro n
    exact (hsmooth_eq (hφtest n)).symm
  have hChosen : bilinFormOfCoeff A hwu hvw = rhs v :=
    tendsto_nhds_unique hLhs_tendsto hEq_tendsto
  calc
    bilinFormOfCoeff A hwu' hv = bilinFormOfCoeff A hwu hv := by
      exact bilinFormOfCoeff_eq_left hΩ A hwu' hwu hv
    _ = bilinFormOfCoeff A hwu hvw := by
      exact bilinFormOfCoeff_eq_right hΩ A hwu hv hvw
    _ = rhs v := hChosen
end DeGiorgi
