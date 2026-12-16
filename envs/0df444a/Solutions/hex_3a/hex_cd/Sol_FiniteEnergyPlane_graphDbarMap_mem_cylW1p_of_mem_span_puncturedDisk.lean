-- Prove2me | solution 1 for FiniteEnergyPlane.graphDbarMap_mem_cylW1p_of_mem_span_puncturedDisk
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @Mazecto
-- created : 2026-12-16T10:42:05.632384+00:00
-- url     : https://prove2.me/submissions/fb64a7c3-c90b-4b8e-b1f7-a72a482ca04e
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_0a.hex_dc.Def_FiniteEnergyPlane_SpanningDisk
import Definitions.hex_6f.hex_ea.Def_FiniteEnergyPlane_ExpC1Close
import Definitions.hex_be.hex_c3.Def_FiniteEnergyPlane_GraphChart
import Definitions.hex_57.hex_8e.Def_FredholmBanach_Setting
import Mathlib.Analysis.InnerProductSpace.Calculus
import Theorems.hex_b9.hex_dc.Thm_FiniteEnergyPlane_graphDbarJet_eq_weightedJet
import Theorems.hex_12.hex_f7.Thm_FiniteEnergyPlane_contDiffOn_graphDbarPoint
import Theorems.hex_7f.hex_b8.Thm_FiniteEnergyPlane_cylJet1_mem_cylW1p_of_memLp
import Theorems.hex_4a.hex_b4.Thm_FiniteEnergyPlane_graphDbarJet_zero_section_contDiffOn_puncturedDisk
import Theorems.hex_d8.hex_ea.Thm_FiniteEnergyPlane_contDiffOn_jtilde_of_contDiff



/-!
# TS glue: generic facts about weighted jets of test maps
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace TSG

/-- Points at distance `≥ r` from every puncture. -/
def away (Γ₀ : Finset ℂ) (r : ℝ) : Set ℂ := {z | ∀ ζ ∈ Γ₀, r ≤ ‖z - ζ‖}

lemma isClosed_away (Γ₀ : Finset ℂ) (r : ℝ) : IsClosed (away Γ₀ r) := by
  have : away Γ₀ r = ⋂ ζ ∈ Γ₀, {z : ℂ | r ≤ ‖z - ζ‖} := by ext z; simp [away]
  rw [this]
  exact isClosed_biInter fun ζ _ => isClosed_le continuous_const (continuous_id.sub continuous_const).norm

lemma continuous_cylWeight (Γ₀ : Finset ℂ) : Continuous (cylWeight Γ₀) := by
  unfold cylWeight
  exact continuous_finset_prod _ fun ζ _ => (continuous_id.sub continuous_const).norm

lemma cylWeight_eq_zero {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∈ (Γ₀ : Set ℂ)) : cylWeight Γ₀ z = 0 :=
  Finset.prod_eq_zero (i := z) hz (by simp)

lemma cylWeight_ne_zero {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) : cylWeight Γ₀ z ≠ 0 := by
  unfold cylWeight
  rw [Finset.prod_ne_zero_iff]
  intro ζ hζ
  rw [norm_ne_zero_iff, sub_ne_zero]
  rintro rfl
  exact hz hζ

lemma pow_le_cylWeight {Γ₀ : Finset ℂ} {r : ℝ} (hr : 0 ≤ r) {z : ℂ} (hz : z ∈ away Γ₀ r) :
    r ^ Γ₀.card ≤ cylWeight Γ₀ z := by
  unfold cylWeight
  rw [← Finset.prod_const]
  exact Finset.prod_le_prod (fun _ _ => hr) hz

lemma contDiffAt_cylWeight {Γ₀ : Finset ℂ} {z : ℂ} (hz : z ∉ (Γ₀ : Set ℂ)) :
    ContDiffAt ℝ ∞ (cylWeight Γ₀) z := by
  unfold cylWeight
  refine contDiffAt_prod fun ζ hζ => ?_
  have hne : z - ζ ≠ 0 := by
    rw [sub_ne_zero]
    rintro rfl
    exact hz hζ
  have hc : ContDiffAt ℝ ∞ (fun y : ℂ => y - ζ) z := by fun_prop
  exact ContDiffAt.norm ℝ hc hne

lemma ae_mem (Γ₀ : Finset ℂ) : ∀ᵐ z ∂(cylDiskMeasure Γ₀), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
  have h1 : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) := by
    have ha : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∈ ball (0 : ℂ) 1 :=
      ae_restrict_mem measurableSet_ball
    have hb : ∀ᵐ z ∂(volume.restrict (ball (0 : ℂ) 1)), z ∉ (Γ₀ : Set ℂ) := by
      have hc : (volume : Measure ℂ) (Γ₀ : Set ℂ) = 0 := (Γ₀.finite_toSet).measure_zero _
      exact ae_restrict_of_ae (measure_eq_zero_iff_ae_notMem.1 hc)
    filter_upwards [ha, hb] with z hz1 hz2 using ⟨hz1, hz2⟩
  exact (withDensity_absolutelyContinuous _ _).ae_le h1

lemma cylLpOrZero_congr {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] {f g : ℂ → X}
    (h : f =ᵐ[cylDiskMeasure Γ₀] g) : cylLpOrZero Γ₀ f = cylLpOrZero Γ₀ g := by
  by_cases hf : MemLp f 4 (cylDiskMeasure Γ₀)
  · have hg : MemLp g 4 (cylDiskMeasure Γ₀) := hf.ae_eq h
    unfold cylLpOrZero
    rw [dif_pos hf, dif_pos hg]
    exact (MemLp.toLp_eq_toLp_iff hf hg).2 h
  · have hg : ¬ MemLp g 4 (cylDiskMeasure Γ₀) := fun hg => hf (hg.ae_eq h.symm)
    unfold cylLpOrZero
    rw [dif_neg hf, dif_neg hg]

lemma coeFn_cylLpOrZero {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] {f : ℂ → X}
    (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    (cylLpOrZero Γ₀ f : ℂ → X) =ᵐ[cylDiskMeasure Γ₀] f := by
  unfold cylLpOrZero
  rw [dif_pos hf]
  exact hf.coeFn_toLp

lemma cylLpOrZero_add {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f g : ℂ → X} (hf : MemLp f 4 (cylDiskMeasure Γ₀)) (hg : MemLp g 4 (cylDiskMeasure Γ₀)) :
    cylLpOrZero Γ₀ (f + g) = cylLpOrZero Γ₀ f + cylLpOrZero Γ₀ g := by
  unfold cylLpOrZero
  rw [dif_pos hf, dif_pos hg, dif_pos (hf.add hg)]
  exact MemLp.toLp_add hf hg

lemma cylLpOrZero_smul {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {f : ℂ → X} (a : ℝ) (hf : MemLp f 4 (cylDiskMeasure Γ₀)) :
    cylLpOrZero Γ₀ (a • f) = a • cylLpOrZero Γ₀ f := by
  unfold cylLpOrZero
  rw [dif_pos hf, dif_pos (hf.const_smul a)]
  exact MemLp.toLp_const_smul a hf

/-- A function vanishing on the punctured disk near `Γ₀` and continuous on the rest of the closed
disk is in `L⁴`. -/
lemma memLp_of_continuousOn_away {Γ₀ : Finset ℂ} {X : Type} [NormedAddCommGroup X]
    {r : ℝ} (hr : 0 < r) {f : ℂ → X} (hf : ContinuousOn f (closedBall 0 1 ∩ away Γ₀ r))
    (h0 : ∀ z ∈ ball (0 : ℂ) 1, z ∉ away Γ₀ r → f z = 0) :
    MemLp f 4 (cylDiskMeasure Γ₀) := by
  set μ := cylDiskMeasure Γ₀ with hμ
  set A := away Γ₀ r with hA
  have hAm : MeasurableSet A := (isClosed_away Γ₀ r).measurableSet
  have hball : ∀ᵐ z ∂μ, z ∈ ball (0 : ℂ) 1 := (ae_mem Γ₀).mono fun z hz => hz.1
  have heq : f =ᵐ[μ] A.indicator f := by
    filter_upwards [hball] with z hz
    by_cases hzA : z ∈ A
    · rw [indicator_of_mem hzA]
    · rw [indicator_of_notMem hzA, h0 z hz hzA]
  refine (MemLp.ae_eq heq.symm ?_)
  rw [memLp_indicator_iff_restrict hAm]
  -- finite measure
  have hfin : μ A ≠ (⊤ : ℝ≥0∞) := by
    rw [hμ, cylDiskMeasure, withDensity_apply _ hAm, Measure.restrict_restrict hAm]
    refine ne_of_lt (lt_of_le_of_lt (lintegral_mono_ae (g := fun _ => ENNReal.ofReal
      (((r ^ Γ₀.card)⁻¹) ^ 2)) ?_) ?_)
    · refine (ae_restrict_mem (hAm.inter measurableSet_ball)).mono fun z hz => ?_
      refine ENNReal.ofReal_le_ofReal ?_
      have h1 : 0 < r ^ Γ₀.card := pow_pos hr _
      have h2 := pow_le_cylWeight hr.le hz.1
      gcongr
      exact inv_nonneg.2 (by unfold cylWeight; positivity)
    · rw [setLIntegral_const]
      refine ENNReal.mul_lt_top ENNReal.ofReal_lt_top ?_
      refine lt_of_le_of_lt (measure_mono inter_subset_right) ?_
      exact measure_ball_lt_top
  have : IsFiniteMeasure (μ.restrict A) := isFiniteMeasure_restrict.2 hfin
  -- the compact set
  set K := closedBall (0 : ℂ) 1 ∩ A with hK
  have hKc : IsCompact K := (isCompact_closedBall 0 1).inter_right (isClosed_away Γ₀ r)
  obtain ⟨C, hC⟩ : ∃ C, ∀ z ∈ K, ‖f z‖ ≤ C := by
    obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn hf
    exact ⟨C, hC⟩
  have hKae : ∀ᵐ z ∂(μ.restrict A), z ∈ K := by
    rw [ae_restrict_iff' hAm]
    filter_upwards [hball] with z hz hzA using ⟨ball_subset_closedBall hz, hzA⟩
  have hres : (μ.restrict A).restrict K = μ.restrict A := Measure.restrict_eq_self_of_ae_mem hKae
  have hmeas : AEStronglyMeasurable f (μ.restrict A) := by
    rw [← hres]
    exact hf.aestronglyMeasurable (isClosed_closedBall.inter (isClosed_away Γ₀ r)).measurableSet
  exact MemLp.of_bound hmeas C (hKae.mono fun z hz => hC z hz)

/-- An open subset of the punctured disk of `cylDiskMeasure`-measure zero is empty. -/
lemma eq_empty_of_measure_zero {Γ₀ : Finset ℂ} {U : Set ℂ} (hU : IsOpen U)
    (hsub : U ⊆ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ)) (h0 : cylDiskMeasure Γ₀ U = 0) : U = ∅ := by
  by_contra hne
  rw [← ne_eq, ← nonempty_iff_ne_empty] at hne
  have hUm := hU.measurableSet
  rw [cylDiskMeasure, withDensity_apply _ hUm] at h0
  have hmeas : Measurable fun z : ℂ => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2) :=
    ENNReal.measurable_ofReal.comp
      (((continuous_cylWeight Γ₀).measurable.inv).pow_const 2)
  have hpos : 0 < ∫⁻ z in U, ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)
      ∂(volume.restrict (ball (0 : ℂ) 1)) := by
    rw [setLIntegral_pos_iff hmeas]
    have hsupp : Function.support (fun z : ℂ => ENNReal.ofReal ((cylWeight Γ₀ z)⁻¹ ^ 2)) ∩ U = U := by
      refine inter_eq_right.2 fun z hz => ?_
      rw [Function.mem_support, ne_eq, ENNReal.ofReal_eq_zero, not_le]
      exact pow_pos (inv_pos.2 (lt_of_le_of_ne (by unfold cylWeight; positivity)
        (cylWeight_ne_zero (hsub hz).2).symm)) 2
    rw [hsupp, Measure.restrict_apply hUm, inter_eq_left.2 fun z hz => (hsub hz).1]
    exact hU.measure_pos _ hne
  exact hpos.ne' h0

/-- Test maps vanish to all orders near the punctures. -/
lemma iteratedFDeriv_eq_zero_of_near {Γ₀ : Finset ℂ} {v : ℂ → ℂ} {r : ℝ}
    (hv : ∀ z : ℂ, (∃ w ∈ Γ₀, ‖z - w‖ < r) → v z = 0) {z : ℂ} (hz : ∃ w ∈ Γ₀, ‖z - w‖ < r)
    (k : ℕ) : iteratedFDeriv ℝ k v z = 0 := by
  obtain ⟨ζ, hζ, hzζ⟩ := hz
  have hev : v =ᶠ[𝓝 z] fun _ => 0 := by
    have hb : ball ζ r ∈ 𝓝 z := isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; exact hzζ)
    filter_upwards [hb] with y hy
    exact hv y ⟨ζ, hζ, by rw [mem_ball, dist_eq_norm] at hy; exact hy⟩
  rw [(hev.iteratedFDeriv ℝ k).eq_of_nhds, iteratedFDeriv_fun_zero]
  rfl

end TSG

end

end FiniteEnergyPlane

/-!
# Kreg leaf TS 3acdb221: glue
-/

namespace FiniteEnergyPlane

open MeasureTheory Metric Set Filter Topology
open scoped ContDiff ENNReal

noncomputable section

namespace TSG

lemma cda {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (k : ℕ) (z : ℂ) : ContDiffAt ℝ k v z :=
  hv.contDiffAt.of_le (by exact_mod_cast le_top)

lemma not_away {Γ₀ : Finset ℂ} {r : ℝ} {z : ℂ} (hz : z ∉ away Γ₀ r) : ∃ ζ ∈ Γ₀, ‖z - ζ‖ < r := by
  simp only [away, mem_setOf_eq, not_forall, not_le] at hz
  obtain ⟨ζ, hζ, h⟩ := hz
  exact ⟨ζ, hζ, h⟩

lemma memLp_jet_test {Γ₀ : Finset ℂ} {v : ℂ → ℂ} (hv : v ∈ cylTestMaps Γ₀) :
    MemLp v 4 (cylDiskMeasure Γ₀) ∧
      MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) 4 (cylDiskMeasure Γ₀) ∧
      MemLp (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) 4 (cylDiskMeasure Γ₀) := by
  obtain ⟨hvs, r, hr, hv0⟩ := hv
  refine ⟨memLp_of_continuousOn_away hr hvs.continuous.continuousOn
      (fun z _ hz => hv0 z (not_away hz)),
    memLp_of_continuousOn_away hr
      ((continuous_cylWeight Γ₀).smul (hvs.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))).continuousOn
      (fun z _ hz => by rw [iteratedFDeriv_eq_zero_of_near hv0 (not_away hz), smul_zero]),
    memLp_of_continuousOn_away hr
      (((continuous_cylWeight Γ₀).pow 2).smul
        (hvs.continuous_iteratedFDeriv (WithTop.coe_le_coe.2 le_top))).continuousOn
      (fun z _ hz => by rw [iteratedFDeriv_eq_zero_of_near hv0 (not_away hz), smul_zero])⟩

lemma cylJet2_add {Γ₀ : Finset ℂ} {v v' : ℂ → ℂ} (hv : v ∈ cylTestMaps Γ₀)
    (hv' : v' ∈ cylTestMaps Γ₀) : cylJet2 Γ₀ (v + v') = cylJet2 Γ₀ v + cylJet2 Γ₀ v' := by
  obtain ⟨a0, a1, a2⟩ := memLp_jet_test hv
  obtain ⟨b0, b1, b2⟩ := memLp_jet_test hv'
  have e1 : (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (v + v') z) =
      (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) +
        (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v' z) := by
    funext z
    rw [Pi.add_apply, iteratedFDeriv_add_apply (cda hv.1 1 z) (cda hv'.1 1 z), smul_add]
  have e2 : (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 (v + v') z) =
      (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) +
        (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v' z) := by
    funext z
    rw [Pi.add_apply, iteratedFDeriv_add_apply (cda hv.1 2 z) (cda hv'.1 2 z), smul_add]
  unfold cylJet2
  rw [e1, e2, cylLpOrZero_add a0 b0, cylLpOrZero_add a1 b1, cylLpOrZero_add a2 b2]
  rfl

lemma cylJet2_smul {Γ₀ : Finset ℂ} {v : ℂ → ℂ} (hv : v ∈ cylTestMaps Γ₀) (a : ℝ) :
    cylJet2 Γ₀ (a • v) = a • cylJet2 Γ₀ v := by
  obtain ⟨a0, a1, a2⟩ := memLp_jet_test hv
  have e1 : (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (a • v) z) =
      a • (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z) := by
    funext z
    rw [Pi.smul_apply, iteratedFDeriv_const_smul_apply (cda hv.1 1 z), smul_comm]
  have e2 : (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 (a • v) z) =
      a • (fun z => (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z) := by
    funext z
    rw [Pi.smul_apply, iteratedFDeriv_const_smul_apply (cda hv.1 2 z), smul_comm]
  unfold cylJet2
  rw [e1, e2, cylLpOrZero_smul a a0, cylLpOrZero_smul a a1, cylLpOrZero_smul a a2]
  rfl

lemma zero_mem_test (Γ₀ : Finset ℂ) : (0 : ℂ → ℂ) ∈ cylTestSections Γ₀ :=
  ⟨⟨contDiff_const, 1, one_pos, fun _ _ => rfl⟩, fun _ => rfl⟩

lemma add_mem_test {Γ₀ : Finset ℂ} {v v' : ℂ → ℂ} (hv : v ∈ cylTestSections Γ₀)
    (hv' : v' ∈ cylTestSections Γ₀) : v + v' ∈ cylTestSections Γ₀ := by
  obtain ⟨⟨hs, r, hr, h0⟩, him⟩ := hv
  obtain ⟨⟨hs', r', hr', h0'⟩, him'⟩ := hv'
  refine ⟨⟨hs.add hs', min r r', lt_min hr hr', fun z ⟨ζ, hζ, h⟩ => ?_⟩, fun t => ?_⟩
  · rw [Pi.add_apply, h0 z ⟨ζ, hζ, lt_of_lt_of_le h (min_le_left _ _)⟩,
      h0' z ⟨ζ, hζ, lt_of_lt_of_le h (min_le_right _ _)⟩, add_zero]
  · rw [Pi.add_apply, Complex.add_im, him t, him' t, add_zero]

lemma smul_mem_test {Γ₀ : Finset ℂ} {v : ℂ → ℂ} (hv : v ∈ cylTestSections Γ₀) (a : ℝ) :
    a • v ∈ cylTestSections Γ₀ := by
  obtain ⟨⟨hs, r, hr, h0⟩, him⟩ := hv
  refine ⟨⟨hs.const_smul a, r, hr, fun z hz => ?_⟩, fun t => ?_⟩
  · rw [Pi.smul_apply, h0 z hz, smul_zero]
  · rw [Pi.smul_apply, Complex.smul_im, him t, smul_zero]

lemma cylJet2_zero (Γ₀ : Finset ℂ) : cylJet2 Γ₀ 0 = 0 := by
  have h := cylJet2_smul (zero_mem_test Γ₀).1 0
  rw [zero_smul, zero_smul] at h
  exact h

lemma exists_of_mem_span {Γ₀ : Finset ℂ} {x : CylJet2 Γ₀}
    (hx : x ∈ Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀)) :
    ∃ v ∈ cylTestSections Γ₀, x = cylJet2 Γ₀ v := by
  induction hx using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨v, hv, rfl⟩ := hy
    exact ⟨v, hv, rfl⟩
  | zero => exact ⟨0, zero_mem_test Γ₀, (cylJet2_zero Γ₀).symm⟩
  | add y y' _ _ ih ih' =>
    obtain ⟨v, hv, rfl⟩ := ih
    obtain ⟨v', hv', rfl⟩ := ih'
    exact ⟨v + v', add_mem_test hv hv', (cylJet2_add hv.1 hv'.1).symm⟩
  | smul a y _ ih =>
    obtain ⟨v, hv, rfl⟩ := ih
    exact ⟨a • v, smul_mem_test hv a, (cylJet2_smul hv.1 a).symm⟩

/-- The weighted defect of the graph of `v`. -/
def gfun (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ) (v : ℂ → ℂ) : ℂ → ℂ :=
  fun z => cylWeight Γ₀ z • graphDbarPoint Φ Jt (z, v z, iteratedFDeriv ℝ 1 v z)

lemma gfun_props (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ) {RΦ c R' : ℝ}
    (hG : ContDiffOn ℝ ∞ (graphDbarPoint Φ Jt)
      {q | (q.1, q.2.1) ∈ (ball (0 : ℂ) RΦ \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c})
    (hR' : R' ≤ RΦ) {v : ℂ → ℂ} (hv : ContDiff ℝ ∞ v) (hvc : ∀ z ∈ ball (0 : ℂ) R', ‖v z‖ < c) :
    ContDiffOn ℝ ∞ (gfun Φ Jt Γ₀ v) (ball (0 : ℂ) R' \ (Γ₀ : Set ℂ)) ∧
      ∀ z ∈ ball (0 : ℂ) R' \ (Γ₀ : Set ℂ),
        graphDbarJet Φ Jt Γ₀ z (v z) (iteratedFDeriv ℝ 1 v z) (iteratedFDeriv ℝ 2 v z) =
          (gfun Φ Jt Γ₀ v z, cylWeight Γ₀ z • iteratedFDeriv ℝ 1 (gfun Φ Jt Γ₀ v) z) := by
  have hO : IsOpen {q : ℂ × ℂ × (ℂ [×1]→L[ℝ] ℂ) |
      (q.1, q.2.1) ∈ (ball (0 : ℂ) RΦ \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c} :=
    ((isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball).preimage
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd))
  have hmap : ContDiff ℝ ∞ (fun z : ℂ => (z, v z, iteratedFDeriv ℝ 1 v z)) :=
    contDiff_id.prodMk (hv.prodMk (hv.iteratedFDeriv_right (by simp)))
  have hat : ∀ z ∈ ball (0 : ℂ) R' \ (Γ₀ : Set ℂ),
      ContDiffAt ℝ ∞ (graphDbarPoint Φ Jt) (z, v z, iteratedFDeriv ℝ 1 v z) := by
    intro z hz
    refine hG.contDiffAt (hO.mem_nhds ?_)
    exact ⟨⟨ball_subset_ball hR' hz.1, hz.2⟩, mem_ball_zero_iff.2 (hvc z hz.1)⟩
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · refine ContDiffAt.contDiffWithinAt ?_
    exact (contDiffAt_cylWeight hz.2).smul (ContDiffAt.comp (g := graphDbarPoint Φ Jt)
      (f := fun z : ℂ => (z, v z, iteratedFDeriv ℝ 1 v z)) z (hat z hz) hmap.contDiffAt)
  · exact graphDbarJet_eq_weightedJet Φ Jt Γ₀ v hv z
      ((contDiffAt_cylWeight hz.2).differentiableAt (by simp))
      ((hat z hz).differentiableAt (by simp))


set_option maxHeartbeats 1000000 in
lemma core (Φ : ℂ × ℂ → V 1) (Jt : V 1 → V 1 →L[ℝ] V 1) (Γ₀ : Finset ℂ) {RΦ c : ℝ}
    (hc : 0 < c) (hRΦ : 1 < RΦ)
    (hG : ContDiffOn ℝ ∞ (graphDbarPoint Φ Jt)
      {q | (q.1, q.2.1) ∈ (ball (0 : ℂ) RΦ \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c})
    (hbgL : MemLp (fun z => graphDbarJet Φ Jt Γ₀ z 0 0 0) 4 (cylDiskMeasure Γ₀))
    {v : ℂ → ℂ} (hvS : v ∈ cylTestSections Γ₀)
    (hsmall : ∀ᵐ z ∂cylDiskMeasure Γ₀, ‖(cylJet2 Γ₀ v).1 z‖ < c / 2) :
    graphDbarMap Φ Jt Γ₀ (cylJet2 Γ₀ v) ∈ cylW1p Γ₀ := by
  -- `x` is the jet of a test section
  have hvT := hvS.1
  obtain ⟨hvs, rv, hrv, hv0⟩ := hvT
  obtain ⟨m0, m1, m2⟩ := memLp_jet_test hvS.1
  -- pointwise bound on the punctured disk
  have hae : ∀ᵐ z ∂cylDiskMeasure Γ₀, ‖v z‖ < c / 2 := by
    filter_upwards [hsmall, coeFn_cylLpOrZero m0] with z hz h1
    have : (cylJet2 Γ₀ v).1 z = v z := h1
    rw [← this]; exact hz
  have hpt : ∀ z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ), ‖v z‖ ≤ c / 2 := by
    obtain ⟨U, hU⟩ : ∃ U : Set ℂ, U = {z | z ∈ ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ∧ c / 2 < ‖v z‖} :=
      ⟨_, rfl⟩
    have hUo : IsOpen U := hU ▸
      (isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).inter
        (isOpen_lt continuous_const hvs.continuous.norm)
    have hU0 : cylDiskMeasure Γ₀ U = 0 :=
      measure_eq_zero_iff_ae_notMem.2 (hae.mono fun z hz hzU => lt_asymm hz (hU ▸ hzU).2)
    have hUe := eq_empty_of_measure_zero hUo (fun z hz => (hU ▸ hz).1) hU0
    intro z hz
    by_contra hlt
    have : z ∈ U := hU ▸ ⟨hz, lt_of_not_ge hlt⟩
    rw [hUe] at this
    exact this
  have hcl : ∀ z ∈ closedBall (0 : ℂ) 1, ‖v z‖ ≤ c / 2 := by
    have hsub : ball (0 : ℂ) 1 ⊆ {z | ‖v z‖ ≤ c / 2} := by
      intro z hz
      by_cases hzΓ : z ∈ (Γ₀ : Set ℂ)
      · show ‖v z‖ ≤ c / 2
        rw [hv0 z ⟨z, hzΓ, by simpa using hrv⟩, norm_zero]
        exact (half_pos hc).le
      · exact hpt z ⟨hz, hzΓ⟩
    have hclosed : IsClosed {z | ‖v z‖ ≤ c / 2} :=
      isClosed_le hvs.continuous.norm continuous_const
    rw [← closure_ball (0 : ℂ) one_ne_zero]
    exact closure_minimal hsub hclosed
  -- a radius `R' > 1` on which `‖v‖ < c`
  obtain ⟨ε, hε, hεsub⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (isOpen_lt hvs.continuous.norm continuous_const)
    (fun z hz => lt_of_le_of_lt (hcl z hz) (half_lt_self hc))
  rw [thickening_closedBall hε zero_le_one] at hεsub
  obtain ⟨R', hR'def⟩ : ∃ R', R' = min (ε + 1) RΦ := ⟨_, rfl⟩
  have hR'1 : 1 < R' := hR'def ▸ lt_min (by linarith) hRΦ
  have hR'Φ : R' ≤ RΦ := hR'def ▸ min_le_right _ _
  have hvc : ∀ z ∈ ball (0 : ℂ) R', ‖v z‖ < c := fun z hz =>
    hεsub (ball_subset_ball (hR'def ▸ min_le_left _ _) hz)
  have h0c : ∀ z ∈ ball (0 : ℂ) R', ‖(fun _ : ℂ => (0 : ℂ)) z‖ < c := fun z _ => by
    simpa using hc
  obtain ⟨hgs, hgj⟩ := gfun_props Φ (Jt) Γ₀ hG hR'Φ hvs hvc
  obtain ⟨hg0s, hg0j⟩ := gfun_props Φ (Jt) Γ₀ hG hR'Φ contDiff_const h0c
  obtain ⟨g, hg⟩ : ∃ g, g = gfun Φ Jt Γ₀ v := ⟨_, rfl⟩
  obtain ⟨g0, hg0⟩ : ∃ g0, g0 = gfun Φ Jt Γ₀ (fun _ : ℂ => (0 : ℂ)) := ⟨_, rfl⟩
  rw [← hg] at hgs hgj
  rw [← hg0] at hg0s hg0j
  have hO : IsOpen (ball (0 : ℂ) R' \ (Γ₀ : Set ℂ)) := isOpen_ball.sdiff Γ₀.finite_toSet.isClosed
  have hsubO : ball (0 : ℂ) 1 \ (Γ₀ : Set ℂ) ⊆ ball (0 : ℂ) R' \ (Γ₀ : Set ℂ) :=
    fun z hz => ⟨ball_subset_ball hR'1.le hz.1, hz.2⟩
  -- the map is the weighted 1-jet of `g`
  have hjet : ∀ᵐ z ∂cylDiskMeasure Γ₀,
      graphDbarJet Φ (Jt) Γ₀ z ((cylJet2 Γ₀ v).1 z)
        ((cylWeight Γ₀ z)⁻¹ • (cylJet2 Γ₀ v).2.1 z)
        (((cylWeight Γ₀ z)⁻¹) ^ 2 • (cylJet2 Γ₀ v).2.2 z) =
        (g z, cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) := by
    filter_upwards [ae_mem Γ₀, coeFn_cylLpOrZero m0, coeFn_cylLpOrZero m1,
      coeFn_cylLpOrZero m2] with z hz h1 h2 h3
    have e1 : (cylJet2 Γ₀ v).1 z = v z := h1
    have e2 : (cylJet2 Γ₀ v).2.1 z = cylWeight Γ₀ z • iteratedFDeriv ℝ 1 v z := h2
    have e3 : (cylJet2 Γ₀ v).2.2 z = (cylWeight Γ₀ z) ^ 2 • iteratedFDeriv ℝ 2 v z := h3
    have hw : cylWeight Γ₀ z ≠ 0 := cylWeight_ne_zero hz.2
    rw [e1, e2, e3, inv_smul_smul₀ hw, smul_smul, ← mul_pow, inv_mul_cancel₀ hw, one_pow,
      one_smul]
    exact hgj z (hsubO hz)
  have heq : graphDbarMap Φ (Jt) Γ₀ (cylJet2 Γ₀ v) = cylJet1 Γ₀ g :=
    Prod.ext (cylLpOrZero_congr (hjet.mono fun z hz => congrArg Prod.fst hz))
      (cylLpOrZero_congr (hjet.mono fun z hz => congrArg Prod.snd hz))
  rw [heq]
  -- integrability of the background jet
  have hbg := hbgL
  have hbg0 : ∀ᵐ z ∂cylDiskMeasure Γ₀, graphDbarJet Φ (Jt) Γ₀ z 0 0 0 =
      (g0 z, cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g0 z) := by
    filter_upwards [ae_mem Γ₀] with z hz
    have := hg0j z (hsubO hz)
    simp only [iteratedFDeriv_fun_zero] at this
    exact this
  have mg0 : MemLp g0 4 (cylDiskMeasure Γ₀) :=
    ((ContinuousLinearMap.fst ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).comp_memLp' hbg).ae_eq
      (hbg0.mono fun z hz => by simp [hz])
  have mg0' : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g0 z) 4 (cylDiskMeasure Γ₀) :=
    ((ContinuousLinearMap.snd ℝ ℂ (ℂ [×1]→L[ℝ] ℂ)).comp_memLp' hbg).ae_eq
      (hbg0.mono fun z hz => by simp [hz])
  -- `g = g0` near the punctures
  have hnear : ∀ z : ℂ, (∃ ζ ∈ Γ₀, ‖z - ζ‖ < rv) → g =ᶠ[𝓝 z] g0 := by
    rintro z ⟨ζ, hζ, hzζ⟩
    have hb : ball ζ rv ∈ 𝓝 z := isOpen_ball.mem_nhds (by rw [mem_ball, dist_eq_norm]; exact hzζ)
    filter_upwards [hb] with y hy
    have hy' : ∃ ζ ∈ Γ₀, ‖y - ζ‖ < rv := ⟨ζ, hζ, by rw [mem_ball, dist_eq_norm] at hy; exact hy⟩
    rw [hg, hg0]
    unfold gfun
    rw [hv0 y hy', iteratedFDeriv_eq_zero_of_near hv0 hy' 1, iteratedFDeriv_fun_zero]
    rfl
  have hawayO : closedBall (0 : ℂ) 1 ∩ away Γ₀ rv ⊆ ball (0 : ℂ) R' \ (Γ₀ : Set ℂ) := by
    rintro z ⟨hz1, hz2⟩
    refine ⟨lt_of_le_of_lt (mem_closedBall_zero_iff.1 hz1) (by simpa using hR'1) |>
      mem_ball_zero_iff.2, fun hzΓ => ?_⟩
    have := hz2 z hzΓ
    rw [sub_self, norm_zero] at this
    linarith
  have hDcont : ∀ {f : ℂ → ℂ}, ContDiffOn ℝ ∞ f (ball (0 : ℂ) R' \ (Γ₀ : Set ℂ)) →
      ContinuousOn (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 f z)
        (closedBall (0 : ℂ) 1 ∩ away Γ₀ rv) := by
    intro f hf
    have h1 := hf.continuousOn_iteratedFDerivWithin (m := 1) (by simp) hO.uniqueDiffOn
    have h2 : ContinuousOn (iteratedFDeriv ℝ 1 f) (ball (0 : ℂ) R' \ (Γ₀ : Set ℂ)) :=
      h1.congr fun z hz => (iteratedFDerivWithin_of_isOpen 1 hO hz).symm
    exact ((continuous_cylWeight Γ₀).continuousOn.smul h2).mono hawayO
  have md0 : MemLp (g - g0) 4 (cylDiskMeasure Γ₀) := by
    refine memLp_of_continuousOn_away hrv ((hgs.continuousOn.sub hg0s.continuousOn).mono hawayO)
      fun z _ hz => ?_
    rw [Pi.sub_apply, (hnear z (not_away hz)).eq_of_nhds, sub_self]
  have md1 : MemLp ((fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) -
      fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g0 z) 4 (cylDiskMeasure Γ₀) := by
    refine memLp_of_continuousOn_away hrv ((hDcont hgs).sub (hDcont hg0s)) fun z _ hz => ?_
    rw [Pi.sub_apply, ((hnear z (not_away hz)).iteratedFDeriv ℝ 1).eq_of_nhds, sub_self]
  have mg : MemLp g 4 (cylDiskMeasure Γ₀) := by
    have := MemLp.add (ε := ℂ) md0 mg0
    rwa [sub_add_cancel] at this
  have mg' : MemLp (fun z => cylWeight Γ₀ z • iteratedFDeriv ℝ 1 g z) 4 (cylDiskMeasure Γ₀) := by
    have := MemLp.add (ε := ℂ [×1]→L[ℝ] ℂ) md1 mg0'
    rwa [sub_add_cancel] at this
  exact cylJet1_mem_cylW1p_of_memLp Γ₀ g R' hR'1 hgs mg mg'

end TSG

open TSG in
theorem graphDbarMap_mem_cylW1p_of_mem_span_puncturedDisk_aux (H : V 1 → ℝ)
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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, ∃ c₁ > 0, ∀ p ∈ ball p₀ r,
      ∀ x ∈ Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀),
        (∀ᵐ z ∂cylDiskMeasure Γ₀, ‖x.1 z‖ < c₁ ∧ ‖x.2.1 z‖ < c₁) →
          graphDbarMap Φ (Jtilde H (J p)) Γ₀ x ∈ cylW1p Γ₀ := by
  obtain ⟨r, hr, hED, -⟩ := graphDbarJet_zero_section_contDiffOn_puncturedDisk H hH e ρ he z₀ hz₀ C
    hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
  obtain ⟨hc, RΦ, hRΦ, hΦs, hΦbij, -, -, -⟩ := hΦ
  refine ⟨r, hr, c / 2, half_pos hc, fun p hp x hx hsmall => ?_⟩
  -- smoothness of the defect for `J̃_p`
  have hJp : ContDiff ℝ ∞ (J p) :=
    hsmooth.comp (contDiff_const.prodMk contDiff_id)
  have hJts : ContDiffOn ℝ ∞ (Jtilde H (J p)) {y | y ≠ 0} :=
    contDiffOn_jtilde_of_contDiff H hH (J p) hJp
  have hG : ContDiffOn ℝ ∞ (graphDbarPoint Φ (Jtilde H (J p)))
      {q | (q.1, q.2.1) ∈ (ball (0 : ℂ) RΦ \ (Γ₀ : Set ℂ)) ×ˢ ball (0 : ℂ) c} :=
    contDiffOn_graphDbarPoint Φ (Jtilde H (J p)) _
      ((isOpen_ball.sdiff Γ₀.finite_toSet.isClosed).prod isOpen_ball) {y | y ≠ 0}
      isOpen_compl_singleton hΦs (fun q hq => (hΦbij q.1 hq.1 q.2 hq.2).2)
      (fun q hq => (hΦbij q.1 hq.1 q.2 hq.2).1) hJts
  obtain ⟨v, hvS, rfl⟩ := exists_of_mem_span hx
  exact core Φ (Jtilde H (J p)) Γ₀ hc hRΦ hG (hED p hp) hvS (hsmall.mono fun z hz => hz.1)

end

end FiniteEnergyPlane

open FiniteEnergyPlane

open MeasureTheory Metric Filter Topology Set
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
    (c : ℝ) (Φ : ℂ × ℂ → V 1) (hΦ : IsGraphChart H e ρ Γ₀ u₀ c Φ) :
    ∃ r > 0, ∃ c₁ > 0, ∀ p ∈ ball p₀ r,
      ∀ x ∈ Submodule.span ℝ (cylJet2 Γ₀ '' cylTestSections Γ₀),
        (∀ᵐ z ∂cylDiskMeasure Γ₀, ‖x.1 z‖ < c₁ ∧ ‖x.2.1 z‖ < c₁) →
          graphDbarMap Φ (Jtilde H (J p)) Γ₀ x ∈ cylW1p Γ₀ :=
  graphDbarMap_mem_cylW1p_of_mem_span_puncturedDisk_aux H hH e ρ he z₀ hz₀ C hQ J δ hcomp hsmooth p₀ hp₀ Γ₀ u₀ hΓ₀ hu₀ hemb₀ hpos₀ hend₀ c Φ hΦ
