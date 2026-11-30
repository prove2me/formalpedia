-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_ConeSmoothLocalGraph_proof_f25eb5df3510
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-27T04:55:41.57614+00:00
-- url     : https://prove2.me/submissions/ddf9df68-a7dc-493e-8620-9113021c2746

import Mathlib
import Definitions.hex_b8.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsConeSmoothLocalGraph
import Definitions.hex_a6.hex_1a.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsPolyLocalGenerators
import Definitions.hex_b0.hex_97.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_StatementsHolomorphicImplicitGraph
import Definitions.hex_a3.hex_49.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeLocalMass
import Definitions.hex_cc.hex_cd.Def_GroundTheory_HeightsAndTheta_Heights_ArithmeticBezout_PConeSmoothLocalGraph
import Theorems.hex_d8.hex_75.Thm_P2M_GroundTheory_Heights__Heights_HermNorm_pointOfE_apply_5506c77a9eb1
import Theorems.hex_5e.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_hasFDerivAt_eval_pointOf_5ff81200400e
import Theorems.hex_2b.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_fderiv_eval_pointOf_apply_eac24c7ed357
import Theorems.hex_f2.hex_50.Thm_P2M_GroundTheory_Heights__Heights_contDiff_eval_pointOf_42c0fcab6353
import Theorems.hex_cf.hex_18.Thm_P2M_GroundTheory_Heights__Heights_coneTangent_eq_comap_4e9c06d4baf9
import Theorems.hex_58.hex_98.Thm_P2M_GroundTheory_Heights__Heights_finrank_comap_equiv_5735e8ded6df
import Theorems.hex_ee.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HermNorm_continuous_pointOf_0847939ca07e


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
open MvPolynomial Module
noncomputable section
variable {n : ℕ}
namespace GroundTheory.Heights₂.Heights
namespace ConeSmoothLocalGraph
theorem _root_.solution (hGen : PolyLocalGenerators.Statement)
    (hImp : HolomorphicImplicitGraph.Statement) : ConeSmoothLocalGraph.Statement := by
  intro n m h J hJ hdim y hy htan
  have hpy : ∀ q ∈ J, eval (h.pointOf y) q = 0 := hy
  have htanp : finrank ℂ (polyTangent (J : Set (MvPolynomial (Fin n) ℂ)) (h.pointOf y)) = m := by
    rw [← htan, coneTangent_eq_comap, finrank_comap_equiv]
  obtain ⟨q, g, hqJ, hgp, htanq, hgen⟩ := hGen n m J hJ hdim (h.pointOf y) hpy htanp
  set f : Fin (n - m) → EuclideanSpace ℂ (Fin n) → ℂ := fun i w => eval (h.pointOf w) (q i) with hf
  have hker : ∀ z, (⨅ i, LinearMap.ker (fderiv ℂ (f i) z : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] ℂ) :
      Submodule ℂ (EuclideanSpace ℂ (Fin n))) = (polyTangent (Set.range q) (h.pointOf z)).comap
        (h.pointOfE : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] (Fin n → ℂ)) := by
    intro z
    ext v
    simp only [Submodule.mem_iInf, LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Submodule.mem_comap,
      LinearEquiv.coe_coe, HermNorm.pointOfE_apply, hf, fderiv_eval_pointOf_apply]
    constructor
    · rintro hv _ ⟨i, rfl⟩
      exact hv i
    · intro hv i
      exact hv _ ⟨i, rfl⟩
  have hfC : ∀ i, ContDiff ℂ 1 (f i) := fun i => contDiff_eval_pointOf h (q i)
  set V : Set (EuclideanSpace ℂ (Fin n)) := {z | eval (h.pointOf z) g ≠ 0} with hV
  have hVo : IsOpen V :=
    isOpen_ne_fun ((continuous_eval g).comp h.continuous_pointOf) continuous_const
  have hfy : ∀ i, f i y = 0 := fun i => hpy _ (hqJ i)
  have hrank : finrank ℂ ↥(⨅ i, LinearMap.ker (fderiv ℂ (f i) y : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] ℂ) :
      Submodule ℂ (EuclideanSpace ℂ (Fin n))) = m := by
    rw [hker, finrank_comap_equiv, htanq]
  obtain ⟨e, Ω, Φ, U, hU, hyU, hUV, hΩ, hΦ, hG, htanG⟩ := hImp n m f y V hfC hVo hgp hfy hrank
  have hGC : graphPt e Φ '' Ω ⊆ coneSet h J := by
    intro z hz
    rw [hG] at hz
    obtain ⟨hzU, hzq⟩ := hz
    have hgz : eval (h.pointOf z) g ≠ 0 := hUV hzU
    intro r hr
    have hspan : Ideal.span (Set.range q) ≤ RingHom.ker (eval (h.pointOf z)) :=
      Ideal.span_le.2 (by rintro _ ⟨i, rfl⟩; exact hzq i)
    have h0 := hspan (hgen r hr)
    rw [RingHom.mem_ker, map_mul] at h0
    exact (mul_eq_zero.1 h0).resolve_left hgz
  refine ⟨e, Ω, Φ, U, hU, hyU, ?_, hΩ, hΦ, hGC, ?_⟩
  · rintro z ⟨hz, hzU⟩
    rw [hG]
    exact ⟨hzU, fun i => hz _ (hqJ i)⟩
  · intro x hx
    apply le_antisymm
    · rw [htanG x hx, hker, coneTangent_eq_comap]
      intro v hv
      simp only [Submodule.mem_comap] at hv ⊢
      rintro _ ⟨i, rfl⟩
      exact hv (q i) (hqJ i)
    · rintro _ ⟨v, rfl⟩
      intro r hr
      simp only [ContinuousLinearMap.coe_coe]
      by_cases hd : DifferentiableAt ℂ (graphPt e Φ) x
      · have hzero : (fun w => eval (h.pointOf w) r) ∘ graphPt e Φ =ᶠ[nhds x] fun _ => (0 : ℂ) := by
          filter_upwards [hΩ.mem_nhds hx] with w hw
          exact hGC ⟨w, hw, rfl⟩ r hr
        have hD := hzero.fderiv_eq (𝕜 := ℂ)
        rw [fderiv_const_apply, fderiv_comp x (hasFDerivAt_eval_pointOf h r _).differentiableAt hd] at hD
        have hDv := congrArg (fun L : EuclideanSpace ℂ (Fin m) →L[ℂ] ℂ => L v) hD
        simp only [ContinuousLinearMap.coe_comp', Function.comp_apply, Pi.zero_apply,
          ContinuousLinearMap.zero_apply, fderiv_eval_pointOf_apply] at hDv
        exact hDv
      · rw [fderiv_zero_of_not_differentiableAt hd]
        have h0 : h.pointOf 0 = 0 := by simpa using h.pointOf_smul' 0 0
        simp [h0]
end ConeSmoothLocalGraph
end GroundTheory.Heights₂.Heights
