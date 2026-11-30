-- Prove2me | solution 1 for ReciprocityTheory.AnForm.P.conv_dens_of_closed
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-28T02:27:48.541101+00:00
-- url     : https://prove2.me/submissions/e9d5b851-1343-4d98-a54c-ea6a1f90af0e

import Definitions.hex_bd.hex_4f.Def_ReciprocityTheory_AnalyticForms_LeviForms_IsRegFamilyInhabitStatement
import Definitions.hex_d3.hex_c6.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_PotentialContDiffAt
import Definitions.hex_2e.hex_fd.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_IntegrableOnTargetOfTsupport
import Definitions.hex_61.hex_82.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_LocDens
import Definitions.hex_b7.hex_5b.Def_ReciprocityTheory_AnalyticForms_LeviForms_MixedIntegralInclusionExclusion
import Theorems.hex_d3.hex_30.Thm_ReciprocityTheory_AnForm_P_tendstoUniformlyOn_comp_continuous
import Theorems.hex_35.hex_3b.Thm_ReciprocityTheory_AnForm_P_continuous_hessL
import Theorems.hex_ff.hex_f9.Thm_ReciprocityTheory_AnForm_P_hessC_base_continuousOn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
private theorem hessC_eq_lemma_3 {D : ℕ} (φ : (Fin D → ℂ) → ℝ) (z : Fin D → ℂ) :
    hessC φ z = hessL (fderiv ℝ (fderiv ℝ φ) z) := rfl
private theorem hessL_add_lemma_2 {D : ℕ} (H1 H2 : (Fin D → ℂ) →L[ℝ] (Fin D → ℂ) →L[ℝ] ℝ) :
    hessL (H1 + H2) = hessL H1 + hessL H2 := by
  funext i k
  simp only [hessL, ContinuousLinearMap.add_apply, Pi.add_apply]
  push_cast
  ring
private theorem evCD_lemma_5 {D : ℕ} {g : (Fin D → ℂ) → ℝ} {O : Set (Fin D → ℂ)}
    (hg : ContDiffOn ℝ ∞ g O) (hO : IsOpen O) {y : Fin D → ℂ} (hy : y ∈ O) :
    ∀ᶠ z in 𝓝 y, ContDiffAt ℝ (2 : ℕ) g z := by
  filter_upwards [hO.mem_nhds hy] with z hz
  exact contDiffAt_infty.1 (hg.contDiffAt (hO.mem_nhds hz)) 2
private theorem hessC_add_lemma_4 {D : ℕ} (f g : (Fin D → ℂ) → ℝ) (y : Fin D → ℂ)
    (hf : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ (2 : ℕ) f z) (hg : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ (2 : ℕ) g z) :
    hessC (fun z => f z + g z) y = hessC f y + hessC g y := by
  have h1 : fderiv ℝ (fun z => f z + g z) =ᶠ[𝓝 y] fun z => fderiv ℝ f z + fderiv ℝ g z := by
    filter_upwards [hf, hg] with z hz1 hz2
    exact fderiv_add (hz1.differentiableAt (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))) (hz2.differentiableAt (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two)))
  have hsum : fderiv ℝ (fun z => fderiv ℝ f z + fderiv ℝ g z) y =
      fderiv ℝ (fderiv ℝ f) y + fderiv ℝ (fderiv ℝ g) y :=
    (((hf.self_of_nhds.fderiv_right (m := 1) (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))).differentiableAt (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))).hasFDerivAt.add
      ((hg.self_of_nhds.fderiv_right (m := 1) (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))).differentiableAt (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))).hasFDerivAt).fderiv
  rw [hessC_eq_lemma_3, hessC_eq_lemma_3, hessC_eq_lemma_3, h1.fderiv_eq, hsum, hessL_add_lemma_2]
  all_goals rfl
end
end ReciprocityTheory.AnForm.P
end

set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.AnForm ReciprocityTheory.AnForm.P
open MeasureTheory ReciprocityTheory.AnForm.M FinHolAtlas Filter Topology
open scoped ContDiff
noncomputable section
namespace ReciprocityTheory.AnForm.P
theorem _root_.solution {e : ℕ} {X : Type} [TopologicalSpace X] (A : FinHolAtlas e X)
    (Θ : LocPot X) (s : X → X → ℂ) (th : Fin e → LocPot X) (ph : Fin e → X → ℝ)
    (phT : Fin e → ℝ → X → ℝ) (hB : IsClosed (bdry s)) (hΘ : IsPotential A Θ)
    (hth : ∀ i, IsPotential A (th i)) (hph : ∀ i, A.SmoothOn (bdry s)ᶜ (ph i))
    (hT : ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), ∀ i, A.Smooth (phT i t))
    (hC2 : ∀ i, IsRegFamilyC2 A s (ph i) (phT i)) (j : Fin A.n) (K : Set (Fin e → ℂ))
    (hK : K ⊆ (A.chart j).target ∩ (A.chart j).symm ⁻¹' (bdry s)ᶜ) (hKc : IsCompact K) :
    TendstoUniformlyOn (fun t => locDens A (fun i => th i + LocPot.ofFun (phT i t) + Θ) j)
      (locDens A (fun i => th i + LocPot.ofFun (ph i) + Θ) j) (nhdsWithin 0 (Set.Ioi 0)) K := by
  have hKT : K ⊆ (A.chart j).target := fun y hy => (hK hy).1
  have hO : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' (bdry s)ᶜ) :=
    (A.chart j).isOpen_inter_preimage_symm hB.isOpen_compl
  have hOt : IsOpen ((A.chart j).target ∩ (A.chart j).symm ⁻¹' Set.univ) :=
    (A.chart j).isOpen_inter_preimage_symm isOpen_univ
  have hpot : ∀ Q : LocPot X, IsPotential A Q → ∀ y ∈ (A.chart j).target,
      ∀ᶠ z in 𝓝 y, ContDiffAt ℝ (2 : ℕ) (fun y' => Q.φ ((A.chart j).symm y) ((A.chart j).symm y')) z :=
    fun Q hQ y hy => evCD_lemma_5 (hQ.1 ((A.chart j).symm y) j)
      ((A.chart j).isOpen_inter_preimage_symm (Q.isOpen_U _)) ⟨hy, Q.mem_U _⟩
  obtain ⟨Gm, hGm⟩ : ∃ Gm : (Fin e → Fin e → Fin e → ℂ) → ℝ,
      ∀ Ms, Gm Ms = (e.factorial : ℝ) * (2 / Real.pi) ^ e * (mdisc Ms).re := ⟨_, fun _ => rfl⟩
  have hGc : Continuous Gm := by
    rw [show Gm = fun Ms => (e.factorial : ℝ) * (2 / Real.pi) ^ e * (mdisc Ms).re from funext hGm]
    refine continuous_const.mul (Complex.continuous_re.comp ?_)
    unfold mdisc
    refine continuous_const.mul (continuous_finset_sum _ fun T' _ => continuous_const.mul ?_)
    first
      | exact Continuous.matrix_det (continuous_finset_sum _ fun k _ => continuous_apply k)
      | fun_prop
  have hE : ∀ u : Fin e → X → ℝ,
      (∀ k, ∀ y ∈ K, ∀ᶠ z in 𝓝 y, ContDiffAt ℝ (2 : ℕ) (u k ∘ (A.chart j).symm) z) →
      ∀ y ∈ K, locDens A (fun i => th i + LocPot.ofFun (u i) + Θ) j y =
        Gm (fun k => hessL (fderiv ℝ (fderiv ℝ fun y' => (th k).φ ((A.chart j).symm y) ((A.chart j).symm y')) y) + hessL (fderiv ℝ (fderiv ℝ (u k ∘ (A.chart j).symm)) y) + hessL (fderiv ℝ (fderiv ℝ fun y' => Θ.φ ((A.chart j).symm y) ((A.chart j).symm y')) y)) := by
    intro u hu y hy
    have hM : (fun k => hessC (fun y' => (th k + LocPot.ofFun (u k) + Θ).φ ((A.chart j).symm y) ((A.chart j).symm y')) y) =
        fun k => hessL (fderiv ℝ (fderiv ℝ fun y' => (th k).φ ((A.chart j).symm y) ((A.chart j).symm y')) y) + hessL (fderiv ℝ (fderiv ℝ (u k ∘ (A.chart j).symm)) y) + hessL (fderiv ℝ (fderiv ℝ fun y' => Θ.φ ((A.chart j).symm y) ((A.chart j).symm y')) y) := by
      funext k
      have hfun : (fun y' => (th k + LocPot.ofFun (u k) + Θ).φ ((A.chart j).symm y) ((A.chart j).symm y')) =
          fun y' => ((th k).φ ((A.chart j).symm y) ((A.chart j).symm y') + (u k ∘ (A.chart j).symm) y') + Θ.φ ((A.chart j).symm y) ((A.chart j).symm y') := rfl
      have h12 : ∀ᶠ z in 𝓝 y, ContDiffAt ℝ (2 : ℕ)
          (fun y' => (th k).φ ((A.chart j).symm y) ((A.chart j).symm y') + (u k ∘ (A.chart j).symm) y') z :=
        ((hpot (th k) (hth k) y (hKT hy)).and (hu k y hy)).mono fun z hz => hz.1.add hz.2
      rw [hfun, hessC_add_lemma_4 (fun y' => (th k).φ ((A.chart j).symm y) ((A.chart j).symm y') + (u k ∘ (A.chart j).symm) y')
          (fun y' => Θ.φ ((A.chart j).symm y) ((A.chart j).symm y')) y h12 (hpot Θ hΘ y (hKT hy)),
        hessC_add_lemma_4 (fun y' => (th k).φ ((A.chart j).symm y) ((A.chart j).symm y')) (u k ∘ (A.chart j).symm) y
          (hpot (th k) (hth k) y (hKT hy)) (hu k y hy)]
      rw [hessC_eq_lemma_3, hessC_eq_lemma_3, hessC_eq_lemma_3]
      all_goals rfl
    rw [hGm]
    show (e.factorial : ℝ) * (2 / Real.pi) ^ e *
        (mdisc fun k => hessC (fun y' => (th k + LocPot.ofFun (u k) + Θ).φ ((A.chart j).symm y) ((A.chart j).symm y')) y).re =
      (e.factorial : ℝ) * (2 / Real.pi) ^ e *
        (mdisc fun k => hessL (fderiv ℝ (fderiv ℝ fun y' => (th k).φ ((A.chart j).symm y) ((A.chart j).symm y')) y) + hessL (fderiv ℝ (fderiv ℝ (u k ∘ (A.chart j).symm)) y) + hessL (fderiv ℝ (fderiv ℝ fun y' => Θ.φ ((A.chart j).symm y) ((A.chart j).symm y')) y)).re
    rw [hM]
  have hc2 : ∀ k, ContinuousOn (fderiv ℝ (fderiv ℝ (ph k ∘ (A.chart j).symm))) K := fun k y hy =>
    (((contDiffAt_infty.1 ((hph k j).contDiffAt (hO.mem_nhds (hK hy))) 2).fderiv_right (m := 1)
      (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))).fderiv_right (m := 0) (by first | exact le_top | (simp; done) | (norm_num; done) | exact le_of_eq (by norm_num) | exact le_of_eq one_add_one_eq_two | (simp; exact le_of_eq one_add_one_eq_two))).continuousAt.continuousWithinAt
  have hbk : ∀ k, Bornology.IsBounded ((fderiv ℝ (fderiv ℝ (ph k ∘ (A.chart j).symm))) '' K) := fun k =>
    (hKc.image_of_continuousOn (hc2 k)).isBounded
  have hcf : ContinuousOn (fun y k => hessL (fderiv ℝ (fderiv ℝ fun y' => (th k).φ ((A.chart j).symm y) ((A.chart j).symm y')) y) + hessL (fderiv ℝ (fderiv ℝ (ph k ∘ (A.chart j).symm)) y) + hessL (fderiv ℝ (fderiv ℝ fun y' => Θ.φ ((A.chart j).symm y) ((A.chart j).symm y')) y)) K :=
    continuousOn_pi.2 fun k =>
      ((((hessC_base_continuousOn A (th k) (hth k) j).mono hKT)).add
        (continuous_hessL.comp_continuousOn (hc2 k))).add
        ((hessC_base_continuousOn A Θ hΘ j).mono hKT)
  have hG : TendstoUniformlyOn (fun t y k => hessL (fderiv ℝ (fderiv ℝ fun y' => (th k).φ ((A.chart j).symm y) ((A.chart j).symm y')) y) + hessL (fderiv ℝ (fderiv ℝ (phT k t ∘ (A.chart j).symm)) y) + hessL (fderiv ℝ (fderiv ℝ fun y' => Θ.φ ((A.chart j).symm y) ((A.chart j).symm y')) y))
      (fun y k => hessL (fderiv ℝ (fderiv ℝ fun y' => (th k).φ ((A.chart j).symm y) ((A.chart j).symm y')) y) + hessL (fderiv ℝ (fderiv ℝ (ph k ∘ (A.chart j).symm)) y) + hessL (fderiv ℝ (fderiv ℝ fun y' => Θ.φ ((A.chart j).symm y) ((A.chart j).symm y')) y)) (nhdsWithin 0 (Set.Ioi 0)) K := by
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    have hk : ∀ k, ∀ᶠ t in nhdsWithin 0 (Set.Ioi 0), ∀ y ∈ K,
        dist (hessL (fderiv ℝ (fderiv ℝ (ph k ∘ (A.chart j).symm)) y)) (hessL (fderiv ℝ (fderiv ℝ (phT k t ∘ (A.chart j).symm)) y)) < ε := fun k =>
      Metric.tendstoUniformlyOn_iff.1 (tendstoUniformlyOn_comp_continuous hessL continuous_hessL _ _
        (hbk k) ((hC2 k j K hK hKc).2.2)) ε hε
    filter_upwards [Filter.eventually_all.2 hk] with t ht y hy
    rw [dist_pi_lt_iff hε]
    intro k
    try dsimp only
    rw [dist_add_right, dist_add_left]
    exact ht k y hy
  have hlim := tendstoUniformlyOn_comp_continuous Gm hGc _ _
    (hKc.image_of_continuousOn hcf).isBounded hG
  refine (hlim.congr ?_).congr_right ?_
  · filter_upwards [hT] with t ht y hy
    exact (hE (fun k => phT k t)
      (fun k y' hy' => evCD_lemma_5 (ht k j) hOt ⟨(hK hy').1, Set.mem_univ _⟩) y hy).symm
  · intro y hy
    exact (hE ph (fun k y' hy' => evCD_lemma_5 (hph k j) hO (hK hy')) y hy).symm
end ReciprocityTheory.AnForm.P
