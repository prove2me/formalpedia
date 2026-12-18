-- Prove2me | solution 1 for ScreeningTollsDamages.corollary_2
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T06:03:19.688965+00:00
-- url     : https://prove2.me/submissions/18543025-a523-40f1-a198-56292391672f

import Mathlib
import Definitions.hex_62.hex_ec.Def_ScreeningTollsDamages_Mechanism
import Definitions.hex_a6.hex_34.Def_ScreeningTollsDamages_PiecewiseCkOn
import Definitions.hex_66.hex_b2.Def_ScreeningTollsDamages_Assumption1
import Definitions.hex_f8.hex_9f.Def_ScreeningTollsDamages_tollMech
import Definitions.hex_10.hex_2a.Def_ScreeningTollsDamages_TollCostModel
import Theorems.hex_04.hex_0d.Thm_ScreeningTollsDamages_Gen_rep
import Theorems.hex_11.hex_4e.Thm_ScreeningTollsDamages_Gen_toll_feasible
import Theorems.hex_58.hex_80.Thm_ScreeningTollsDamages_Gen_mc_exists
import Theorems.hex_b8.hex_87.Thm_ScreeningTollsDamages_Gen_core

open MeasureTheory ScreeningTollsDamages ScreeningTollsDamages.Mechanism

namespace ASMc2

lemma tsq_meas (L : ℝ) : MeasurableSet (typeSquare L) := by
  unfold typeSquare; exact measurableSet_Icc.prod measurableSet_Icc

lemma tsq_compact (L : ℝ) : IsCompact (typeSquare L) := by
  unfold typeSquare; exact isCompact_Icc.prod isCompact_Icc

lemma dens_int {L : ℝ} (g : ℝ → ℝ → ℝ)
    (hgc : ContinuousOn (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare L))
    (hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2) (F : ℝ × ℝ → ℝ) :
    ∫ q, F q ∂(densityMeasure L g) = ∫ q in typeSquare L, g q.1 q.2 * F q := by
  unfold densityMeasure
  rw [integral_withDensity_eq_integral_toReal_smul₀]
  · refine setIntegral_congr_fun (tsq_meas L) (fun q hq => ?_)
    simp only [smul_eq_mul, ENNReal.toReal_ofReal (hg0 q hq)]
  · exact ENNReal.measurable_ofReal.comp_aemeasurable (hgc.aemeasurable (tsq_meas L))
  · exact ae_of_all _ (fun _ => ENNReal.ofReal_lt_top)

lemma closure_box {L : ℝ} (hL : 0 < L) :
    closure (Set.Ioo 0 L ×ˢ Set.Ioo 0 L) = typeSquare L := by
  rw [closure_prod_eq, closure_Ioo hL.ne]; rfl

lemma box_sub {L : ℝ} : Set.Ioo 0 L ×ˢ Set.Ioo 0 L ⊆ typeSquare L :=
  Set.prod_mono Set.Ioo_subset_Icc_self Set.Ioo_subset_Icc_self

lemma nonneg_of_interior {L : ℝ} (hL : 0 < L) (φ : ℝ × ℝ → ℝ)
    (hc : ContinuousOn φ (typeSquare L)) (hpos : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 ≤ φ p) :
    ∀ p ∈ typeSquare L, 0 ≤ φ p := by
  intro p hp
  have hp' : p ∈ closure (Set.Ioo 0 L ×ˢ Set.Ioo 0 L) := by rw [closure_box hL]; exact hp
  exact ContinuousWithinAt.closure_le (f := fun _ => (0 : ℝ)) hp' continuousWithinAt_const
    ((hc p hp).mono box_sub) hpos

lemma pw1 {L : ℝ} (hL : 0 < L) : PiecewiseCkOn 1 (fun _ => (1 : ℝ)) 0 L := by
  refine ⟨1, fun i => (i : ℝ) * L, ?_, by simp, by simp, ?_⟩
  · intro i j hij
    have : (i : ℝ) < (j : ℝ) := by exact_mod_cast hij
    simp only
    nlinarith
  · intro i
    exact ⟨fun _ => 1, contDiffOn_const, fun x _ => rfl⟩

lemma toll_A2 {L : ℝ} (hL : 0 < L) (cA cB : ℝ) : Assumption2 L (tollMech cA cB) :=
  ⟨fun _ _ => pw1 hL, fun _ _ => pw1 hL⟩

/-- supply bounds for the representation of a feasible mechanism -/
lemma supply_bounds {L : ℝ} (hL : 0 ≤ L) (μ : Measure (ℝ × ℝ)) (sA sB : ℝ) (hsA : 0 ≤ sA)
    (hsB : 0 ≤ sB) (M : Mechanism) (hM : M.Feasible (typeSquare L) μ sA sB) :
    μ {p | p ∈ typeSquare L ∧ M.util (0, p.2) (0, p.2) < M.util (p.1, 0) (p.1, 0)} ≤
        ENNReal.ofReal sA ∧
    μ {p | p ∈ typeSquare L ∧ M.util (p.1, 0) (p.1, 0) < M.util (0, p.2) (0, p.2)} ≤
        ENNReal.ofReal sB ∧
    μ {p | p ∈ typeSquare L ∧ 0 < max (M.util (p.1, 0) (p.1, 0)) (M.util (0, p.2) (0, p.2))} ≤
        ENNReal.ofReal (sA + sB) := by
  obtain ⟨hW, hIC, hIR, hA, hB⟩ := hM
  obtain ⟨hu, -, -, -, -, -, hgA, hgB, hpart⟩ := Gen.rep hL M hW hIC hIR
  refine ⟨le_trans (measure_mono ?_) hA, le_trans (measure_mono ?_) hB, ?_⟩
  · rintro p ⟨hp, hlt⟩; exact ⟨hp, hgA p hp hlt⟩
  · rintro p ⟨hp, hlt⟩; exact ⟨hp, hgB p hp hlt⟩
  · rw [ENNReal.ofReal_add hsA hsB]
    refine le_trans (measure_mono ?_) (le_trans (measure_union_le _ _) (add_le_add hA hB))
    rintro p ⟨hp, hpos⟩
    rw [← hu p hp] at hpos
    have hne := hpart p hp hpos
    rcases hg : M.good p with _ | gd
    · exact absurd hg hne
    · cases gd
      · left; exact ⟨hp, hg⟩
      · right; exact ⟨hp, hg⟩

end ASMc2

open ASMc2 in
theorem solution (Ftil : MeasureTheory.Measure (ℝ × ℝ × ℝ)) (rlo rhi : ℝ)
    (g lam : ℝ → ℝ → ℝ) (hmod : TollCostModel Ftil rlo rhi g lam) (sA sB : ℝ)
    (hs : TwoDimSupply sA sB)
    (hg : ∀ p ∈ Set.Ioo 0 (1 / rlo) ×ˢ Set.Ioo 0 (1 / rlo), 0 < g p.1 p.2)
    (hgL : ∃ K : NNReal, LipschitzOnWith K (fun p : ℝ × ℝ => g p.1 p.2) (typeSquare (1 / rlo)))
    (hlgL : ∃ K : NNReal,
      LipschitzOnWith K (fun p : ℝ × ℝ => lam p.1 p.2 * g p.1 p.2) (typeSquare (1 / rlo)))
    (hAHA : AntiHazardShape (fun w o => wAntiHazardA g lam w o) (Set.Ioo 0 (1 / rlo)))
    (hAHB : AntiHazardShape (fun w o => wAntiHazardB g lam o w) (Set.Ioo 0 (1 / rlo))) :
    ∃ cA cB : ℝ, IsMarketClearing (typeSquare (1 / rlo)) (densityMeasure (1 / rlo) g) sA sB cA cB ∧
      IsOptimalIn (Assumption2 (1 / rlo)) (typeSquare (1 / rlo)) (densityMeasure (1 / rlo) g) sA sB
        (fun q => lam q.1 q.2) 0 (tollMech cA cB) := by
  obtain ⟨hrlo, -, hprob, hcb, -, hmap, hlam⟩ := hmod
  set L := 1 / rlo with hLdef
  have hL : 0 < L := by positivity
  obtain ⟨K, hK⟩ := hgL
  obtain ⟨K', hK'⟩ := hlgL
  have hgc := hK.continuousOn
  have hhc := hK'.continuousOn
  have hg0 : ∀ p ∈ typeSquare L, 0 ≤ g p.1 p.2 :=
    nonneg_of_interior hL _ hgc (fun p hp => (hg p hp).le)
  -- total mass
  have hmeasT : Measurable costTransform := by unfold costTransform; fun_prop
  have htot : ∫ p in typeSquare L, g p.1 p.2 = 1 := by
    have h1 : (densityMeasure L g) Set.univ = 1 := by
      rw [← hmap, Measure.map_apply hmeasT MeasurableSet.univ, Set.preimage_univ, measure_univ]
    unfold densityMeasure at h1
    rw [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal] at h1
    · exact (ENNReal.ofReal_eq_one).1 h1
    · exact hgc.integrableOn_compact (tsq_compact L)
    · exact (ae_restrict_iff' (tsq_meas L)).2 (ae_of_all _ hg0)
  -- λ g ≥ 0
  have hh0i : ∀ p ∈ Set.Ioo 0 L ×ˢ Set.Ioo 0 L, 0 ≤ lam p.1 p.2 * g p.1 p.2 := by
    intro p0 hp0
    by_contra hneg
    push Not at hneg
    set h : ℝ × ℝ → ℝ := fun p => lam p.1 p.2 * g p.1 p.2 with hhdef
    have hopen : IsOpen (Set.Ioo 0 L ×ˢ Set.Ioo 0 L) := isOpen_Ioo.prod isOpen_Ioo
    have hcont : ContinuousAt h p0 :=
      hhc.continuousAt (Filter.mem_of_superset (hopen.mem_nhds hp0) box_sub)
    obtain ⟨δ, hδ, hδh⟩ := Metric.continuousAt_iff.1 hcont (-(h p0) / 2) (by linarith)
    obtain ⟨r, hr, hrb⟩ := Metric.isOpen_iff.1 hopen p0 hp0
    set ρ := min δ r / 2 with hρ
    have hρpos : 0 < ρ := by positivity
    have hρδ : ρ < δ := by have := min_le_left δ r; linarith
    have hρr : ρ < r := by have := min_le_right δ r; linarith
    set B := Metric.closedBall p0 ρ
    have hBbox : B ⊆ Set.Ioo 0 L ×ˢ Set.Ioo 0 L := fun q hq =>
      hrb (Metric.mem_ball.2 (lt_of_le_of_lt (Metric.mem_closedBall.1 hq) hρr))
    have hBT : B ⊆ typeSquare L := hBbox.trans box_sub
    have hBneg : ∀ q ∈ B, h q ≤ h p0 / 2 := by
      intro q hq
      have := hδh (lt_of_le_of_lt (Metric.mem_closedBall.1 hq) hρδ)
      rw [Real.dist_eq] at this
      have := (abs_lt.1 this).2
      linarith
    have hBmeas : MeasurableSet B := Metric.isClosed_closedBall.measurableSet
    have hid := hlam B hBmeas
    -- LHS ≥ 0
    have hlhs : 0 ≤ ∫ p in costTransform ⁻¹' B, p.2.2 ∂Ftil := by
      apply integral_nonneg_of_ae
      have hae : ∀ᵐ p ∂Ftil, p ∈ costBox rlo rhi := by
        rw [ae_iff]; exact hcb
      filter_upwards [ae_restrict_of_ae hae] with p hp
      exact le_trans hrlo.le hp.2.2.1
    -- RHS < 0
    have hrhs : ∫ q in B, lam q.1 q.2 ∂(densityMeasure L g) < 0 := by
      rw [← integral_indicator hBmeas, dens_int g hgc hg0]
      have : ∫ q in typeSquare L, g q.1 q.2 * B.indicator (fun q => lam q.1 q.2) q =
          ∫ q in B, h q := by
        rw [← integral_indicator (tsq_meas L), ← integral_indicator hBmeas]
        congr 1; funext q
        by_cases hq : q ∈ B
        · simp [Set.indicator_of_mem hq, Set.indicator_of_mem (hBT hq), hhdef, mul_comm]
        · simp [Set.indicator_of_notMem hq]
      rw [this]
      have hint : IntegrableOn h B := (hhc.mono hBT).integrableOn_compact (isCompact_closedBall _ _)
      have hfin : volume B < ⊤ := measure_closedBall_lt_top
      have hle : ∫ q in B, h q ≤ ∫ q in B, h p0 / 2 :=
        setIntegral_mono_on hint (integrableOn_const hfin.ne) hBmeas hBneg
      have hpos : 0 < volume.real B := by
        rw [measureReal_def]
        exact ENNReal.toReal_pos (Metric.measure_closedBall_pos volume p0 hρpos).ne' hfin.ne
      rw [setIntegral_const, smul_eq_mul] at hle
      nlinarith
    linarith
  have hh0 : ∀ p ∈ typeSquare L, 0 ≤ lam p.1 p.2 * g p.1 p.2 :=
    nonneg_of_interior hL _ hhc hh0i
  obtain ⟨hsA, hsB, hsum⟩ := hs
  obtain ⟨cA, cB, hmc⟩ := Gen.mc_exists hL g hgc hg0 hg sA sB hsA hsB (by rw [htot]; exact hsum)
  have htf := Gen.toll_feasible (L := L) (densityMeasure L g) sA sB cA cB hmc
  refine ⟨cA, cB, hmc, toll_A2 hL cA cB, htf.1, ?_⟩
  intro M _ hM
  unfold wObjective
  simp only [zero_mul, add_zero]
  rw [dens_int g hgc hg0, dens_int g hgc hg0]
  obtain ⟨hu, hzero, hcA, hcB, hmA, hmB, -, -, -⟩ := Gen.rep hL.le M hM.1 hM.2.1 hM.2.2.1
  obtain ⟨hbA, hbB, hbP⟩ := supply_bounds hL.le _ sA sB hsA.le hsB.le M hM
  have hcore := Gen.core hL g (fun a b => lam a b * g a b) hgc hg0 hg hhc hh0
    ⟨hAHA.1, hAHA.2.1⟩ ⟨hAHB.1, hAHB.2.1⟩ sA sB cA cB hmc
    (fun a => M.util (a, 0) (a, 0)) (fun b => M.util (0, b) (0, b)) hzero hzero hcA hcB hmA hmB
    hbA hbB hbP
  calc ∫ q in typeSquare L, g q.1 q.2 * (lam q.1 q.2 * M.util q q)
      = ∫ q in typeSquare L, lam q.1 q.2 * g q.1 q.2 *
          max (M.util (q.1, 0) (q.1, 0)) (M.util (0, q.2) (0, q.2)) := by
        refine setIntegral_congr_fun (tsq_meas L) (fun q hq => ?_)
        rw [hu q hq]; ring
    _ ≤ _ := hcore
    _ = ∫ q in typeSquare L, g q.1 q.2 * (lam q.1 q.2 * (tollMech cA cB).util q q) := by
        refine setIntegral_congr_fun (tsq_meas L) (fun q _ => ?_)
        rw [htf.2 q]; ring
