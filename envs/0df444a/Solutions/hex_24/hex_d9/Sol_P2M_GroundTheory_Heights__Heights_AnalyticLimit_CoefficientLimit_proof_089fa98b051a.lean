-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_AnalyticLimit_CoefficientLimit_proof_089fa98b051a
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:03:53.209164+00:00
-- url     : https://prove2.me/submissions/05f6969c-e6c8-4919-aec0-71703ddba63c

import Mathlib
import Definitions.hex_61.hex_a3.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_HessCEqZeroOfEventuallyEqZero
import Definitions.hex_5a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_ConvergenceStatements
import Definitions.hex_37.hex_35.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Convergence
import Theorems.hex_bd.hex_da.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Convergence_proof_691af8b7568f
import Theorems.hex_4f.hex_92.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_evalLin_injective_68fc0d09e903
import Theorems.hex_05.hex_d2.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceRate_proof_cb615c5b80b4
import Theorems.hex_fc.hex_d6.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ConvergenceSigned_proof_f96141aa57a0
import Theorems.hex_33.hex_37.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_EnergySum_proof_8c8ac0b7b261
import Theorems.hex_6a.hex_5b.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_TelescopingFamily_proof_620a6ef5de6f
import Theorems.hex_f9.hex_29.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_Telescoping_proof_3d108e34d8f5
import Theorems.hex_f2.hex_58.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_tendsto_ell_4f8a46707dae
import Theorems.hex_46.hex_2d.Thm_ReciprocityTheory_AnForm_M_ima_apply
import Theorems.hex_6b.hex_e7.Thm_ReciprocityTheory_AnForm_M_rea_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] ReciprocityTheory.AnForm.M.ima_apply
attribute [local simp] ReciprocityTheory.AnForm.M.rea_apply



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory Filter Topology Set
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (ell errE)
noncomputable section
namespace GroundTheory.Heights₂.Heights.AnalyticLimit
namespace CoefficientLimit
theorem _root_.solution (hW : WeightCocycle.Statement)
    (hPol : PolynomialInWeights.Statement) : CoefficientLimit.Statement := by
  classical
  intro X _ _ _ _ _ D A F a a₀ δ L₀ ha ha₀ hδ hL hTV
  have hlim : ∀ x : Option (Fin F.m) → ℝ,
      ∃ y, Tendsto (fun t => F.arithSelfInt a a₀ δ x t) (𝓝[>] 0) (𝓝 y) := by
    intro x
    obtain ⟨M, CE, hM, hCE, hT⟩ := hTV (∑ o, |x o|)
    obtain ⟨C, L₁, hC⟩ :=
      Convergence.proof hW D A F a a₀ δ (∑ o, |x o|) M CE L₀ ha hδ hL hM hCE hT
    obtain ⟨y, hy, -⟩ := ConvergenceRate.proof D (fun t => F.arithSelfInt a a₀ δ x t) C L₁
      fun t t' h1 h2 h3 => hC x le_rfl t t' h1 h2 h3
    exact ⟨y, hy⟩
  choose g hg using hlim
  have hadm : ∀ᶠ t in 𝓝[>] (0 : ℝ), F.Admissible t := by
    filter_upwards [self_mem_nhdsWithin, tendsto_ell.eventually_ge_atTop L₀] with t ht hl
    exact ⟨ht, fun i => (hL i).trans hl⟩
  let V := MvPolynomial.restrictTotalDegree (Option (Fin F.m)) ℝ (D + 1)
  let ev := evalLin (Option (Fin F.m)) (D + 1)
  let W := LinearMap.range ev
  have hWc : IsClosed (W : Set ((Option (Fin F.m) → ℝ) → ℝ)) :=
    Submodule.closed_of_finiteDimensional W
  have ha₀V : a₀ ∈ V := (MvPolynomial.mem_restrictTotalDegree (m := D + 1) (p := a₀)).2 ha₀
  have hmem : ∀ᶠ t in 𝓝[>] (0 : ℝ), (fun x => F.arithSelfInt a a₀ δ x t) ∈ W := by
    filter_upwards [hadm] with t ht
    obtain ⟨q, hq, hqe⟩ := hPol D A F a ha t ht
    have hqV : q ∈ V := (MvPolynomial.mem_restrictTotalDegree (m := D + 1) (p := q)).2 hq
    refine ⟨⟨δ⁻¹ • (a₀ + q), V.smul_mem _ (V.add_mem ha₀V hqV)⟩, ?_⟩
    funext x
    show MvPolynomial.eval x (δ⁻¹ • (a₀ + q)) = F.arithSelfInt a a₀ δ x t
    rw [MvPolynomial.smul_eval, MvPolynomial.eval_add, hqe, Family.arithSelfInt, div_eq_inv_mul]
  have htend : Tendsto (fun t => fun x => F.arithSelfInt a a₀ δ x t) (𝓝[>] 0) (𝓝 g) :=
    tendsto_pi_nhds.2 hg
  have hgW : g ∈ W := hWc.mem_of_tendsto htend hmem
  obtain ⟨P', hP'⟩ := LinearMap.mem_range.1 hgW
  have hevalP : ∀ x, MvPolynomial.eval x P'.1 = g x := fun x => congrFun hP' x
  refine ⟨P'.1, (MvPolynomial.mem_restrictTotalDegree (m := D + 1) (p := P'.1)).1 P'.2, fun x => ?_, fun p hp α => ?_⟩
  · rw [hevalP]
    exact hg x
  · let e := LinearEquiv.ofInjective ev (evalLin_injective _ _)
    let ψ : W →ₗ[ℝ] ℝ := (MvPolynomial.lcoeff ℝ α) ∘ₗ V.subtype ∘ₗ e.symm.toLinearMap
    have hψ : Continuous ψ := LinearMap.continuous_of_finiteDimensional ψ
    have hψe : ∀ v : V, ψ (e v) = (v : MvPolynomial (Option (Fin F.m)) ℝ).coeff α := by
      intro v
      simp [ψ]
    let G : ℝ → W := fun t =>
      if h : (fun x => F.arithSelfInt a a₀ δ x t) ∈ W then ⟨_, h⟩ else 0
    have hG : Tendsto G (𝓝[>] 0) (𝓝 (e P')) := by
      rw [tendsto_subtype_rng]
      have he : ((e P' : W) : (Option (Fin F.m) → ℝ) → ℝ) = g := by
        rw [LinearEquiv.ofInjective_apply]
        exact hP'
      rw [he]
      refine htend.congr' ?_
      filter_upwards [hmem] with t ht
      show _ = ((G t : W) : (Option (Fin F.m) → ℝ) → ℝ)
      simp only [G, dif_pos ht]
    have hlimψ := (hψ.tendsto _).comp hG
    rw [hψe] at hlimψ
    refine hlimψ.congr' ?_
    filter_upwards [hp, hmem] with t hpt ht
    have hpV : p t ∈ V := (MvPolynomial.mem_restrictTotalDegree (m := D + 1) (p := p t)).2 hpt.1
    have hGt : G t = e ⟨p t, hpV⟩ := by
      apply Subtype.ext
      rw [LinearEquiv.ofInjective_apply]
      simp only [G, dif_pos ht]
      funext x
      exact (hpt.2 x).symm
    simp only [Function.comp_apply, hGt, hψe]
end CoefficientLimit
end GroundTheory.Heights₂.Heights.AnalyticLimit
