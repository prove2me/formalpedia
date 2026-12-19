-- Prove2me | solution 1 for RandOrderKnapGAP.Integral.lemma_A_2
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-19T00:29:55.339469+00:00
-- url     : https://prove2.me/submissions/9921a716-a17a-487a-ba49-bde6f3f128cd

import Mathlib

open MeasureTheory
open ProbabilityTheory Set Filter Topology
open scoped unitInterval
noncomputable section
namespace LoadCoupling

variable (μ : Measure ℝ) [IsProbabilityMeasure μ]

def cut (u : I) := {x : ℝ | 0 ≤ x ∧ (u : ℝ) ≤ cdf μ x}
def quant (u : I) := sInf (cut μ u)

omit [IsProbabilityMeasure μ] in
lemma low (u : I) : BddBelow (cut μ u) := ⟨0, fun _ hx => hx.1⟩

variable (hm : μ (Icc 0 1) = 1)
include hm
lemma high (u : I) : (1:ℝ) ∈ cut μ u := by
  refine ⟨zero_le_one,u.2.2.trans ?_⟩
  rw [cdf_eq_real, measureReal_def, show μ (Iic 1) = 1 from
    le_antisymm prob_le_one (hm ▸ measure_mono (Icc_subset_Iic_self : Icc (0:ℝ) 1 ⊆ Iic 1)), ENNReal.toReal_one]
lemma member (u : I) : quant μ u ∈ cut μ u := by
  have ne : (cut μ u).Nonempty := ⟨1,high μ hm u⟩
  refine ⟨le_csInf ne (fun x hx => hx.1),?_⟩
  refine le_of_tendsto_of_tendsto (b := 𝓝[>] (quant μ u)) continuousWithinAt_const
    (continuousWithinAt_Ioi_iff_Ici.mpr ((cdf μ).right_continuous _)) ?_
  refine eventually_nhdsWithin_of_forall fun y hy => ?_
  obtain ⟨z,hz,hzy⟩ := exists_lt_of_csInf_lt ne (show sInf (cut μ u) < y from hy)
  exact hz.2.trans ((cdf μ).mono hzy.le)
lemma meas : Measurable (quant μ) := by
  have m : Monotone (quant μ) := by
    intro u v huv
    have h := member μ hm v
    exact csInf_le (low μ u) ⟨h.1, le_trans (show (u:ℝ) ≤ v from huv) h.2⟩
  exact m.measurable
lemma law : volume.map (quant μ) = μ := by
  apply Measure.ext_of_Iic
  intro x
  rw [Measure.map_apply (meas μ hm) measurableSet_Iic]
  by_cases hx : 0 ≤ x
  · let a : I := ⟨cdf μ x, cdf_nonneg μ x, cdf_le_one μ x⟩
    have e : quant μ ⁻¹' Iic x = Iic a := by
      ext u
      change quant μ u ≤ x ↔ (u:ℝ) ≤ cdf μ x
      exact ⟨fun h => (member μ hm u).2.trans ((cdf μ).mono h),
        fun h => csInf_le (low μ u) ⟨hx,h⟩⟩
    rw [e,unitInterval.volume_Iic]
    exact ofReal_cdf μ x
  · have e : quant μ ⁻¹' Iic x = ∅ := Set.eq_empty_of_forall_notMem
      (fun u hu => hx ((member μ hm u).1.trans hu))
    rw [e,measure_empty]
    symm
    refine measure_mono_null (t := (Icc (0:ℝ) 1)ᶜ) (fun y hy hy' => hx (hy'.1.trans hy)) ?_
    rw [prob_compl_eq_one_sub measurableSet_Icc,hm,tsub_self]

omit hm in
lemma sample (π : Measure (ℝ × ℝ)) [IsFiniteMeasure π] :
    ∃ g : ℝ × ℝ → ℝ, Measurable g ∧
      (π.fst.prod (volume.restrict I)).map (fun x => (x.1, g x)) = π := by
  obtain ⟨f,hf,lawf⟩ := π.condKernel.exists_measurable_map_eq_unitInterval
  let p : ℝ → I := projIcc 0 1 zero_le_one
  have hp : Measurable p := continuous_projIcc.measurable
  let g := fun x : ℝ × ℝ => f x.1 (p x.2)
  have hg : Measurable g := hf.comp (measurable_fst.prodMk (hp.comp measurable_snd))
  refine ⟨g,hg,?_⟩
  have u : (volume.restrict I).map p = volume := by
    rw [← unitInterval.measurePreserving_coe.map_eq,
      Measure.map_map hp measurable_subtype_coe, show p ∘ Subtype.val = id from
        funext (fun x => projIcc_val zero_le_one x), Measure.map_id]
  have e (a : ℝ) : (volume.restrict I).map (f a ∘ p) = π.condKernel a := by
    rw [← Measure.map_map hf.of_uncurry_left hp,u,lawf]
  ext s hs
  have d := congrArg (fun m : Measure (ℝ × ℝ) => m s) (π.disintegrate π.condKernel)
  refine Eq.trans ?_ d
  rw [Measure.map_apply (measurable_fst.prodMk hg) hs,
    Measure.prod_apply ((measurable_fst.prodMk hg) hs)]
  simp only [Measure.compProd_apply hs]
  apply lintegral_congr
  intro a
  rw [← e a, Measure.map_apply (hf.of_uncurry_left.comp hp) (measurable_prodMk_left hs)]
  rfl

end LoadCoupling
open LoadCoupling

theorem solution (ρ ν : Measure ℝ) [IsProbabilityMeasure ρ] [IsProbabilityMeasure ν]
    (hρ : ρ (Set.Icc 0 1) = 1) (hν : ν (Set.Icc 0 1) = 1)
    (hdom : ∀ z ∈ Set.Icc (0 : ℝ) 1, ρ (Set.Ioi z) ≤ ν (Set.Ioi z)) :
    ∃ f : ℝ × ℝ → ℝ, Measurable f ∧ (∀ x : ℝ × ℝ, x.1 ≤ f x) ∧
      (ρ.prod (volume.restrict (Set.Icc (0 : ℝ) 1))).map f = ν := by
  have hle (u : I) : quant ρ u ≤ quant ν u := by
    obtain ⟨h0,hc⟩ := member ν hν u
    have h1 : quant ν u ≤ 1 := csInf_le (low ν u) (high ν hν u)
    have h := hdom (quant ν u) ⟨h0,h1⟩
    apply csInf_le (low ρ u)
    refine ⟨h0,hc.trans ?_⟩
    rw [cdf_eq_real,cdf_eq_real,measureReal_def,measureReal_def]
    apply ENNReal.toReal_mono (measure_ne_top _ _)
    rw [← compl_Ioi,prob_compl_eq_one_sub measurableSet_Ioi,prob_compl_eq_one_sub measurableSet_Ioi]
    exact tsub_le_tsub_left h _
  let pair := fun u : I => (quant ρ u, quant ν u)
  have hp : Measurable pair := (meas ρ hρ).prodMk (meas ν hν)
  let π := volume.map pair
  have fst : π.fst = ρ := (Measure.fst_map_prodMk (meas ν hν)).trans (law ρ hρ)
  obtain ⟨g,hg,eg⟩ := sample π
  rw [fst] at eg
  let M := fun x : ℝ × ℝ => max x.1 x.2
  have hm : Measurable M := measurable_fst.max measurable_snd
  refine ⟨fun x => max x.1 (g x),measurable_fst.max hg,fun x => le_max_left _ _,?_⟩
  change Measure.map (M ∘ fun x : ℝ × ℝ => (x.1,g x)) _ = ν
  rw [← Measure.map_map hm (measurable_fst.prodMk hg),eg]
  unfold π
  rw [Measure.map_map hm hp,show M ∘ pair = quant ν from funext (fun u => max_eq_right (hle u)),law ν hν]

end
