-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarOp_capture_of_isExpC1Close_loopClose_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-19T14:17:40.046099+00:00
-- url     : https://prove2.me/submissions/487a6cd9-bcac-4df2-ae24-96d58603acab
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Theorems.hex_d2.hex_65.Thm_FiniteEnergyPlane_exists_graph_section_of_isExpC1Close_loopClose_puncturedDisk
import Theorems.hex_80.hex_66.Thm_FiniteEnergyPlane_graphDbarMap_cylJet2_eq_zero
import Theorems.hex_ab.hex_1f.Thm_FiniteEnergyPlane_cylJet2_mem_cylW2p_of_memLp
import Theorems.hex_24.hex_21.Thm_FiniteEnergyPlane_exists_weighted_second_deriv_le_of_third_deriv_le
import Theorems.hex_cc.hex_f7.Thm_FiniteEnergyPlane_memLp_cylWeight_rpow



namespace FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

namespace KG

lemma ae_good (Γ₀ : Finset ℂ) :
    ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
  refine (withDensity_absolutelyContinuous _ _).ae_le ?_
  have h1 : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 :=
    ae_restrict_mem measurableSet_ball
  have h2 : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∉ (Γ₀ : Set ℂ) := by
    refine ae_restrict_of_ae ?_
    rw [ae_iff]
    simpa using Γ₀.finite_toSet.measure_zero volume
  filter_upwards [h1, h2] with z hz1 hz2 using ⟨hz1, hz2⟩

lemma aesm {X : Type} [NormedAddCommGroup X] [SecondCountableTopologyEither ℂ X] (Γ₀ : Finset ℂ)
    (f : ℂ → X) (hf : ContinuousOn f (Γ₀ : Set ℂ)ᶜ) :
    AEStronglyMeasurable f (cylDiskMeasure Γ₀) := by
  have hm : MeasurableSet (Γ₀ : Set ℂ)ᶜ := Γ₀.finite_toSet.measurableSet.compl
  have h := hf.aestronglyMeasurable (μ := cylDiskMeasure Γ₀) hm
  rwa [Measure.restrict_eq_self_of_ae_mem] at h
  filter_upwards [ae_good Γ₀] with z hz using hz.2

lemma small {X : Type} [NormedAddCommGroup X] (Γ₀ : Finset ℂ) (f : ℂ → X) (g : ℂ → ℝ) (κ : ℝ)
    (hg : MemLp g 4 (cylDiskMeasure Γ₀)) (hf : AEStronglyMeasurable f (cylDiskMeasure Γ₀))
    (hg0 : ∀ z, 0 ≤ g z) (h : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖f z‖ ≤ κ * g z) :
    MemLp f 4 (cylDiskMeasure Γ₀) ∧ ‖cylLpOrZero Γ₀ f‖ ≤ κ * ‖hg.toLp g‖ := by
  have hae : ∀ᵐ z ∂(cylDiskMeasure Γ₀), ‖f z‖ ≤ κ * ‖g z‖ := by
    filter_upwards [ae_good Γ₀] with z hz
    rw [Real.norm_of_nonneg (hg0 z)]; exact h z hz
  have hm : MemLp f 4 (cylDiskMeasure Γ₀) := hg.of_le_mul hf hae
  refine ⟨hm, ?_⟩
  unfold cylLpOrZero
  rw [dif_pos hm]
  refine Lp.norm_le_mul_norm_of_ae_le_mul ?_
  filter_upwards [hm.coeFn_toLp, hg.coeFn_toLp, hae] with z e1 e2 e3
  rw [e1, e2]; exact e3

lemma contOn_jet (Γ₀ : Finset ℂ) (v : ℂ → ℂ) (hv : ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ) (m : ℕ) :
    ContinuousOn (iteratedFDeriv ℝ m v) (Γ₀ : Set ℂ)ᶜ := by
  have ho : IsOpen (Γ₀ : Set ℂ)ᶜ := Γ₀.finite_toSet.isClosed.isOpen_compl
  exact (hv.continuousOn_iteratedFDerivWithin (by exact_mod_cast le_top) ho.uniqueDiffOn).congr
    fun z hz => (iteratedFDerivWithin_of_isOpen m ho hz).symm

lemma closeMono {H : V 1 → ℝ} {r α ε ε' : ℝ} {Γ Γ₀ : Finset ℂ} {u u₀ : ℂ → V 1} (hle : ε' ≤ ε)
    (hcl : IsExpC1Close H r α ε' Γ u Γ₀ u₀) : IsExpC1Close H r α ε Γ u Γ₀ u₀ := by
  obtain ⟨σ, h1, h2, h3⟩ := hcl
  refine ⟨σ, fun z => (h1 z).trans_le hle, fun z hz hzw => ?_, fun z => ?_⟩
  · obtain ⟨a, b⟩ := h2 z hz hzw
    exact ⟨a.trans_le hle, b.trans_le hle⟩
  · obtain ⟨c, hc⟩ := h3 z
    refine ⟨c, fun q hq => ?_⟩
    obtain ⟨a, b⟩ := hc q hq
    have e : ε' * Real.exp (-(α * q.1)) ≤ ε * Real.exp (-(α * q.1)) :=
      mul_le_mul_of_nonneg_right hle (Real.exp_pos _).le
    exact ⟨a.trans e, b.trans e⟩

/-- Assembly of the jet estimates. -/
lemma fin (Γ₀ : Finset ℂ) (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (v : ℂ → ℂ)
    (β κ' κ₁ K L η : ℝ) (hβ : 0 < β) (hκ'0 : 0 < κ') (hL0 : 0 < L)
    (hL : ∀ z ∈ ball (0 : ℂ) 1, cylWeight Γ₀ z ≤ L)
    (hint : ∀ v : ℂ → ℂ, ContDiffOn ℝ 3 v (ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ κ₁ * cylWeight Γ₀ z ^ β) →
      (∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K) →
      ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
        cylWeight Γ₀ z ^ 2 * ‖iteratedFDeriv ℝ 2 v z‖ ≤ κ' * cylWeight Γ₀ z ^ (β / 2))
    (hg : MemLp (fun z => cylWeight Γ₀ z ^ (β / 2)) 4 (cylDiskMeasure Γ₀))
    (hκ'N : κ' * ‖hg.toLp _‖ < η)
    (hv : ContDiffOn ℝ ∞ v (Γ₀ : Set ℂ)ᶜ) (hvr : ∀ t : ℝ, (v (ccwLoop 1 t)).im = 0)
    (hvb : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ‖v z‖ ≤ min κ₁ (κ' / L ^ (β / 2)) * cylWeight Γ₀ z ^ β ∧
      cylWeight Γ₀ z * ‖iteratedFDeriv ℝ 1 v z‖ ≤ min κ₁ (κ' / L ^ (β / 2)) * cylWeight Γ₀ z ^ β ∧
      cylWeight Γ₀ z ^ 3 * ‖iteratedFDeriv ℝ 3 v z‖ ≤ K ∧
      graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z) = 0) :
    ∃ x : cylW2p Γ₀, ‖x‖ < η ∧ graphDbarMap Φ Jt Γ₀ x = 0 := by
  have hwc : Continuous (cylWeight Γ₀) :=
    continuous_finset_prod _ fun _ _ => (continuous_id.sub continuous_const).norm
  have hw0 : ∀ z, 0 ≤ cylWeight Γ₀ z := fun z => Finset.prod_nonneg fun _ _ => norm_nonneg _
  have hg0 : ∀ z, 0 ≤ cylWeight Γ₀ z ^ (β / 2) := fun z => Real.rpow_nonneg (hw0 z) _
  have hpow : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      min κ₁ (κ' / L ^ (β / 2)) * cylWeight Γ₀ z ^ β ≤ κ' * cylWeight Γ₀ z ^ (β / 2) := by
    intro z hz
    have hzL := hL z hz.1
    have e : cylWeight Γ₀ z ^ β = cylWeight Γ₀ z ^ (β / 2) * cylWeight Γ₀ z ^ (β / 2) := by
      rw [← Real.rpow_add_of_nonneg (hw0 z) (by positivity) (by positivity)]; congr 1; ring
    have e2 : cylWeight Γ₀ z ^ (β / 2) ≤ L ^ (β / 2) := Real.rpow_le_rpow (hw0 z) hzL (by positivity)
    calc min κ₁ (κ' / L ^ (β / 2)) * cylWeight Γ₀ z ^ β ≤ κ' / L ^ (β / 2) * (cylWeight Γ₀ z ^ (β / 2) * L ^ (β / 2)) := by
          rw [e]
          exact mul_le_mul (min_le_right _ _) (mul_le_mul_of_nonneg_left e2 (hg0 z))
            (mul_nonneg (hg0 z) (hg0 z)) (by positivity)
      _ = κ' * cylWeight Γ₀ z ^ (β / 2) := by field_simp
  have hΓo : IsOpen (Γ₀ : Set ℂ)ᶜ := Γ₀.finite_toSet.isClosed.isOpen_compl
  obtain ⟨m0, n0⟩ := small Γ₀ v _ κ' hg (aesm Γ₀ v hv.continuousOn) hg0
    fun z hz => (hvb z hz).1.trans (hpow z hz)
  haveI : SecondCountableTopology ℂ := inferInstance
  obtain ⟨m1, n1⟩ := small Γ₀ (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) _ κ' hg
    (aesm Γ₀ _ (hwc.continuousOn.smul (contOn_jet Γ₀ v hv 1))) hg0 fun z hz => by
      rw [norm_smul, Real.norm_of_nonneg (hw0 z)]
      exact (hvb z hz).2.1.trans (hpow z hz)
  have hD2 := hint v ((hv.mono fun z hz => hz.2).of_le
    (show (((3 : ℕ) : ℕ∞) : WithTop ℕ∞) ≤ ((⊤ : ℕ∞) : WithTop ℕ∞) from WithTop.coe_le_coe.2 le_top))
    (fun z hz => (hvb z hz).2.1.trans
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.rpow_nonneg (hw0 z) _)))
    (fun z hz => (hvb z hz).2.2.1)
  have hc2 : ContinuousOn (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z) (Γ₀ : Set ℂ)ᶜ :=
    ContinuousOn.smul (f := fun z => cylWeight Γ₀ z ^ 2) (hwc.pow 2).continuousOn
      (contOn_jet Γ₀ v hv 2)
  have ha2 : AEStronglyMeasurable (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z)
      (cylDiskMeasure Γ₀) := aesm Γ₀ _ hc2
  have hb2 : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ),
      ‖cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z‖ ≤ κ' * cylWeight Γ₀ z ^ (β / 2) := fun z hz => by
    rw [norm_smul, Real.norm_of_nonneg (pow_nonneg (hw0 z) 2)]
    exact hD2 z hz
  have h2 := small Γ₀ (fun z => cylWeight Γ₀ z ^ 2 • iteratedFDeriv ℝ 2 v z)
    (fun z => cylWeight Γ₀ z ^ (β / 2)) κ' hg ha2 hg0 hb2
  have m2 := h2.1
  have n2 := h2.2
  have hmem : cylJet2 Γ₀ v ∈ cylW2p Γ₀ :=
    cylJet2_mem_cylW2p_of_memLp Γ₀ v 2 one_lt_two (hv.mono fun z hz => hz.2) hvr m0 m1 m2
  have hzero : graphDbarMap Φ Jt Γ₀ (cylJet2 Γ₀ v) = 0 :=
    graphDbarMap_cylJet2_eq_zero Φ _ Γ₀ v hv m0 m1 m2 fun z hz => (hvb z hz).2.2.2
  refine ⟨⟨cylJet2 Γ₀ v, hmem⟩, ?_, hzero⟩
  show ‖cylJet2 Γ₀ v‖ < η
  unfold cylJet2
  rw [Prod.norm_def, Prod.norm_def]
  exact max_lt (n0.trans_lt hκ'N) (max_lt (n1.trans_lt hκ'N) (n2.trans_lt hκ'N))

end KG

set_option maxHeartbeats 400000 in
open KG in
theorem graphDbarOp_capture_of_isExpC1Close_loopClose_puncturedDisk_aux (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ W ∈ 𝓝 ((p₀, 0) : Λ × cylW2p Γ₀),
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
        ∃ x : cylW2p Γ₀, (p, x) ∈ W ∧ graphDbarOp H J Φ Γ₀ (p, x) = 0 := by
  intro α hα
  obtain ⟨r₀, hr₀, β, hβ, hsec⟩ := exists_graph_section_of_isExpC1Close_loopClose_puncturedDisk H hH e ρ he z₀ hz₀ C hQ J δ
    hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ hlift α hα
  refine ⟨r₀, hr₀, fun r hr hrr W hW => ?_⟩
  obtain ⟨K, hK⟩ := hsec r hr hrr
  obtain ⟨η, hη, hηW⟩ := Metric.mem_nhds_iff.1 hW
  have hwc : Continuous (cylWeight Γ₀) :=
    continuous_finset_prod _ fun _ _ => (continuous_id.sub continuous_const).norm
  have hw0 : ∀ z, 0 ≤ cylWeight Γ₀ z := fun z => Finset.prod_nonneg fun _ _ => norm_nonneg _
  obtain ⟨L₀, hL₀⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_bound_of_continuousOn hwc.continuousOn
  obtain ⟨L, hL1, hL₀'⟩ : ∃ L : ℝ, 1 ≤ L ∧ ∀ z ∈ ball (0 : ℂ) 1, cylWeight Γ₀ z ≤ L :=
    ⟨max 1 L₀, le_max_left _ _, fun z hz =>
      ((le_abs_self _).trans (hL₀ z (ball_subset_closedBall hz))).trans (le_max_right _ _)⟩
  have hg : MemLp (fun z => cylWeight Γ₀ z ^ (β / 2)) 4 (cylDiskMeasure Γ₀) :=
    memLp_cylWeight_rpow Γ₀ (β / 2) (by positivity)
  obtain ⟨κ', hκ'0, hκ'N⟩ : ∃ κ' : ℝ, 0 < κ' ∧ κ' * ‖hg.toLp _‖ < η := by
    have hN0 : 0 ≤ ‖hg.toLp _‖ := norm_nonneg _
    generalize ‖hg.toLp _‖ = N at hN0 ⊢
    refine ⟨η / (2 * (N + 1)), by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]; nlinarith
  obtain ⟨κ₁, hκ₁, hint⟩ := exists_weighted_second_deriv_le_of_third_deriv_le Γ₀ β K hβ κ' hκ'0
  have hL0 : 0 < L := one_pos.trans_le hL1
  have hκP : 0 < κ' / L ^ (β / 2) := div_pos hκ'0 (Real.rpow_pos_of_pos hL0 _)
  obtain ⟨ε, hε, hcap⟩ := hK (min κ₁ (κ' / L ^ (β / 2))) (lt_min hκ₁ hκP)
  refine ⟨min ε η, lt_min hε hη, ?_⟩
  intro p hp Γ u hΓ hu hemb hpos hend hpp hcl hloop
  have hcl' : IsExpC1Close H r α ε Γ u Γ₀ u₀ := by
    exact closeMono (min_le_left _ _) hcl
  have hloop' : ∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
      HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε := by
    obtain ⟨c, c₀, a, b, d⟩ := hloop
    exact ⟨c, c₀, a, b, fun t => (d t).trans_le (min_le_left _ _)⟩
  obtain ⟨v, hv, hvr, hvb⟩ := hcap p hp Γ u hΓ hu hemb hpos hend (hpp.trans_le (min_le_left _ _))
    hcl' hloop'
  obtain ⟨x, hx1, hx2⟩ := fin Γ₀ Φ (Jtilde H (J p)) v β κ' κ₁ K L η hβ hκ'0 hL0 hL₀' hint hg hκ'N
    hv hvr (fun z hz => (hvb z hz).2)
  refine ⟨x, hηW ?_, ?_⟩
  · rw [mem_ball, Prod.dist_eq]
    refine max_lt ?_ ?_
    · rw [dist_eq_norm]; exact hpp.trans_le (min_le_right _ _)
    · rw [dist_eq_norm, sub_zero]; exact hx1
  · unfold graphDbarOp
    split_ifs with h
    · exact Subtype.ext hx2
    · rfl

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology
open scoped ContDiff ENNReal NNReal Real

theorem solution (H : V 1 → ℝ)
    (hH : IsStrictlyStarShapedLevel H) (e : ℂ → V 1) (ρ : ℝ) (he : IsEmbeddedDisk H e ρ) (z₀ : ℂ)
    (hz₀ : HasNicelyEllipticPoint e z₀ ρ) (C : ℝ)
    (hQ : ∀ Q : ReebOrbit H, Q.T ≤ C → Q.IsNondegenerate ∧ Q.IsCZAtLeast 3)
    {Λ : Type} [NormedAddCommGroup Λ] [NormedSpace ℝ Λ] [CompleteSpace Λ]
    [TopologicalSpace.SeparableSpace Λ] (J : Λ → V 1 → V 1 →L[ℝ] V 1) (δ : ℝ)
    (hcomp : ∀ p : Λ, ‖p‖ < δ → IsCompatibleXiStructure H (J p))
    (hsmooth : ContDiff ℝ ∞ (fun q : Λ × V 1 => J q.1 q.2))
    (p₀ : Λ) (hp₀ : ‖p₀‖ < δ) (Γ₀ : Finset ℂ) (u₀ : ℂ → V 1) (hΓ₀ : Γ₀.Nonempty)
    (hu₀ : IsDiskCurve H (J p₀) e z₀ (ball 0 ρ) Γ₀ u₀) (hemb₀ : IsEmbeddedOnDisk Γ₀ u₀)
    (hpos₀ : 0 < dlambdaEnergy H (ball 0 1 \ Γ₀) u₀)
    (hend₀ : ∀ z ∈ Γ₀, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u₀ (cylEndAt z) Q (-1))
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ)
    (hlift : ∃ g : ℝ × ℝ → ℂ, Continuous g ∧ ∀ t b : ℝ, |b| < c →
      g (t, b) ∈ ball (0 : ℂ) ρ ∧ Φ (ccwLoop 1 t, (b : ℂ)) = e (g (t, b))) :
    ∀ α : ℝ, 0 < α → ∃ r₀ : ℝ, 0 < r₀ ∧ ∀ r : ℝ, 0 < r → r ≤ r₀ →
      ∀ W ∈ 𝓝 ((p₀, 0) : Λ × cylW2p Γ₀),
      ∃ ε : ℝ, 0 < ε ∧ ∀ p : Λ, ‖p‖ < δ → ∀ (Γ : Finset ℂ) (u : ℂ → V 1),
        Γ.Nonempty → IsDiskCurve H (J p) e z₀ (ball 0 ρ) Γ u → IsEmbeddedOnDisk Γ u →
        0 < dlambdaEnergy H (ball 0 1 \ Γ) u →
        (∀ z ∈ Γ, ∃ Q : ReebOrbit H, Q.T ≤ C ∧ IsNondegenerateEnd H u (cylEndAt z) Q (-1)) →
        ‖p - p₀‖ < ε → IsExpC1Close H r α ε Γ u Γ₀ u₀ →
        (∃ c c₀ : ℝ → ℂ, HasDiskBoundary e z₀ (ball 0 ρ) u c ∧
          HasDiskBoundary e z₀ (ball 0 ρ) u₀ c₀ ∧ ∀ t, dist (c t) (c₀ t) < ε) →
        ∃ x : cylW2p Γ₀, (p, x) ∈ W ∧ graphDbarOp H J Φ Γ₀ (p, x) = 0 :=
  graphDbarOp_capture_of_isExpC1Close_loopClose_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ hlift
