-- Prove2me | solution 1 for DDROFB.theorem_1a
-- status  : ACCEPTED   (prove)
-- author  : @ducloc
-- created : 2026-12-12T18:06:13.473473+00:00
-- url     : https://prove2.me/submissions/f7e3a2e3-606b-4758-8f47-1ab3ea0e44ae

import Mathlib
import Definitions.hex_34.hex_54.Def_DDROFB_supportFn
import Definitions.hex_b8.hex_c4.Def_DDROFB_VaR
import Definitions.hex_da.hex_94.Def_DDROFB_ImpliesGuarantee
open MeasureTheory InnerProductSpace
open scoped ENNReal
open DDROFB

namespace DDROFB

/-- **Quantile bound.** For `0 < ε < 1` and any direction `v`, the probability that `⟪u, v⟫`
exceeds `VaR P ε v` is at most `ε`. This is the right-continuity/attainment property of the
quantile: `VaR P ε v` itself already belongs to the defining set
`{t | 1 - ε ≤ P{⟪u,v⟫ ≤ t}}`. -/
lemma quantile_le {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P]
    {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) (v : EuclideanSpace ℝ (Fin d)) :
    (P {u | VaR P ε v < ⟪u, v⟫_ℝ}).toReal ≤ ε := by
  have hfmeas : Measurable fun u : EuclideanSpace ℝ (Fin d) => ⟪u, v⟫_ℝ :=
    (continuous_id.inner continuous_const).measurable
  have hmeas_le : ∀ t : ℝ, MeasurableSet {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ t} :=
    fun t => measurableSet_le hfmeas measurable_const
  have hmono : Monotone fun t : ℝ => P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ t} := by
    intro s t hst
    exact measure_mono fun u hu => hu.trans hst
  have hfin : ∀ t : ℝ, P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ t} ≠ ∞ := by
    intro t
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    rw [← measure_univ (μ := P)]
    exact measure_mono (Set.subset_univ _)
  -- the defining set of the quantile is nonempty
  have hTne :
      ({t : ℝ | 1 - ε ≤ (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ t}).toReal}).Nonempty := by
    have hunion :
        (⋃ n : ℕ, {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ (n : ℝ)}) = Set.univ := by
      apply Set.eq_univ_of_forall
      intro u
      obtain ⟨n, hn⟩ := exists_nat_ge ⟪u, v⟫_ℝ
      exact Set.mem_iUnion.2 ⟨n, hn⟩
    have hmono' : Monotone (fun n : ℕ =>
        {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ (n : ℝ)}) := by
      intro m n hmn u hu
      have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
      have hu' : ⟪u, v⟫_ℝ ≤ (m : ℝ) := hu
      exact hu'.trans hmn'
    have h := hmono'.measure_iUnion (μ := P)
    rw [hunion, measure_univ] at h
    have h2 : (1 : ℝ) =
        ⨆ n : ℕ, (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ (n : ℝ)}).toReal := by
      calc (1 : ℝ) = ((1 : ℝ≥0∞)).toReal := by rw [ENNReal.toReal_one]
        _ = (⨆ n : ℕ, P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ (n : ℝ)}).toReal := by
              rw [h]
        _ = ⨆ n : ℕ, (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ (n : ℝ)}).toReal := by
              rw [ENNReal.toReal_iSup (fun n => hfin _)]
    have h3 : 1 - ε <
        ⨆ n : ℕ, (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ (n : ℝ)}).toReal := by
      rw [← h2]; linarith
    obtain ⟨n, hn⟩ := exists_lt_of_lt_ciSup h3
    exact ⟨(n : ℝ), hn.le⟩
  -- the defining set is upward closed
  have hTup : ∀ {s t : ℝ},
      1 - ε ≤ (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ s}).toReal → s ≤ t →
      1 - ε ≤ (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ t}).toReal := by
    intro s t hs hst
    exact hs.trans (ENNReal.toReal_mono (hfin t) (hmono hst))
  -- `VaR + δ` belongs to the defining set for every `δ > 0`
  have hstep : ∀ δ : ℝ, 0 < δ →
      1 - ε ≤ (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ VaR P ε v + δ}).toReal := by
    intro δ hδ
    have hlt : sInf {t : ℝ |
        1 - ε ≤ (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ t}).toReal} < VaR P ε v + δ := by
      have hV : VaR P ε v = sInf {t : ℝ |
          1 - ε ≤ (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ t}).toReal} := rfl
      linarith
    obtain ⟨t, ht, htlt⟩ := exists_lt_of_csInf_lt hTne hlt
    exact hTup ht htlt.le
  -- `VaR` itself belongs to the defining set (countable right-continuity)
  have hVaRT : 1 - ε ≤ (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ VaR P ε v}).toReal := by
    have hset : {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ VaR P ε v}
        = ⋂ n : ℕ, {u : EuclideanSpace ℝ (Fin d) |
            ⟪u, v⟫_ℝ ≤ VaR P ε v + 1 / ((n : ℝ) + 1)} := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_iInter]
      constructor
      · intro hu n
        have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith
      · intro hu
        refine le_of_forall_pos_le_add fun δ hδ => ?_
        obtain ⟨n, hn⟩ := exists_nat_one_div_lt hδ
        exact (hu n).trans (by linarith)
    have hanti : Antitone (fun n : ℕ => {u : EuclideanSpace ℝ (Fin d) |
        ⟪u, v⟫_ℝ ≤ VaR P ε v + 1 / ((n : ℝ) + 1)}) := by
      intro m n hmn
      show {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ VaR P ε v + 1 / ((n : ℝ) + 1)}
          ⊆ {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ VaR P ε v + 1 / ((m : ℝ) + 1)}
      intro u hu
      have hu' : ⟪u, v⟫_ℝ ≤ VaR P ε v + 1 / ((n : ℝ) + 1) := hu
      have h1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) := by
        apply one_div_le_one_div_of_le
        · positivity
        · have h2 : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          linarith
      exact le_trans hu' (add_le_add_right h1 _)
    have hInter := hanti.measure_iInter (fun n => (hmeas_le _).nullMeasurableSet) ⟨0, hfin _⟩
    rw [← hset] at hInter
    have htoReal : (P {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ VaR P ε v}).toReal
        = ⨅ n : ℕ, (P {u : EuclideanSpace ℝ (Fin d) |
            ⟪u, v⟫_ℝ ≤ VaR P ε v + 1 / ((n : ℝ) + 1)}).toReal := by
      rw [hInter, ENNReal.toReal_iInf (fun n => hfin _)]
    rw [htoReal]
    exact le_ciInf fun n => hstep _ (by positivity)
  -- conclude by complementation
  have hcompl : {u : EuclideanSpace ℝ (Fin d) | VaR P ε v < ⟪u, v⟫_ℝ}
      = {u : EuclideanSpace ℝ (Fin d) | ⟪u, v⟫_ℝ ≤ VaR P ε v}ᶜ := by
    ext u
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_le]
  rw [hcompl, measure_compl (hmeas_le _) (hfin _), measure_univ,
    ENNReal.toReal_sub_of_le
      (by rw [← measure_univ (μ := P)]; exact measure_mono (Set.subset_univ _))
      ENNReal.one_ne_top,
    ENNReal.toReal_one]
  linarith

end DDROFB

theorem solution {d : ℕ} (U : Set (EuclideanSpace ℝ (Fin d))) (hne : U.Nonempty)
    (hconv : Convex ℝ U) (hcomp : IsCompact U)
    (P : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure P] (ε : ℝ) (hε : 0 < ε)
    (h : ∀ v : EuclideanSpace ℝ (Fin d), VaR P ε v ≤ supportFn U v) :
    ImpliesGuarantee U P ε := by
  intro g hg hgU
  by_cases hε1 : ε < 1
  · -- main case `0 < ε < 1`
    have hgcont : Continuous g := by
      have h' := hg.continuousOn isOpen_univ
      rwa [continuousOn_univ] at h'
    have hAopen : IsOpen {u : EuclideanSpace ℝ (Fin d) | 0 < g u} :=
      isOpen_lt continuous_const hgcont
    have hAconv : Convex ℝ {u : EuclideanSpace ℝ (Fin d) | 0 < g u} := by
      have h' := hg.convex_gt 0
      simpa only [Set.mem_univ, true_and] using h'
    have hdisj : Disjoint {u : EuclideanSpace ℝ (Fin d) | 0 < g u} U := by
      rw [Set.disjoint_left]
      intro u hu1 hu2
      have h2 : g u ≤ 0 := hgU u hu2
      exact absurd hu1 (not_lt.2 h2)
    obtain ⟨φ, c, hφc, hcU⟩ := geometric_hahn_banach_open hAconv hAopen hconv hdisj
    set v : EuclideanSpace ℝ (Fin d) :=
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin d))).symm (-φ) with hv
    have hφv : ∀ x : EuclideanSpace ℝ (Fin d), ⟪v, x⟫_ℝ = -φ x := by
      intro x
      have h' : ⟪v, x⟫_ℝ = (-φ) x := InnerProductSpace.toDual_symm_apply
      simpa only [ContinuousLinearMap.neg_apply] using h'
    -- strict separation of `{g > 0}` from `U`, in inner-product form
    have hsep : ∀ a : EuclideanSpace ℝ (Fin d), 0 < g a → ∀ b ∈ U, ⟪v, b⟫_ℝ < ⟪v, a⟫_ℝ := by
      intro a ha b hb
      have h1 : φ a < c := hφc a ha
      have h2 : c ≤ φ b := hcU b hb
      rw [hφv a, hφv b]
      linarith
    -- the support function is strictly below `⟪v, a⟫` on `{g > 0}`
    have hsupp : ∀ a : EuclideanSpace ℝ (Fin d), 0 < g a → supportFn U v < ⟪v, a⟫_ℝ := by
      intro a ha
      have hcont : ContinuousOn (fun u : EuclideanSpace ℝ (Fin d) => ⟪v, u⟫_ℝ) U :=
        (continuous_const.inner continuous_id).continuousOn
      obtain ⟨bmax, hbmaxU, hbmax⟩ := hcomp.exists_isMaxOn hne hcont
      have hbmax' : ∀ x ∈ U, ⟪v, x⟫_ℝ ≤ ⟪v, bmax⟫_ℝ := isMaxOn_iff.mp hbmax
      have hne' : ((fun u : EuclideanSpace ℝ (Fin d) => ⟪v, u⟫_ℝ) '' U).Nonempty :=
        hne.image _
      show sSup ((fun u : EuclideanSpace ℝ (Fin d) => ⟪v, u⟫_ℝ) '' U) < ⟪v, a⟫_ℝ
      have hle : sSup ((fun u : EuclideanSpace ℝ (Fin d) => ⟪v, u⟫_ℝ) '' U) ≤ ⟪v, bmax⟫_ℝ := by
        refine csSup_le hne' ?_
        rintro y ⟨b, hb, rfl⟩
        exact hbmax' b hb
      have hlt : ⟪v, bmax⟫_ℝ < ⟪v, a⟫_ℝ := hsep a ha bmax hbmaxU
      linarith
    -- hence `{g > 0}` is inside the quantile event
    have hAsub :
        {u : EuclideanSpace ℝ (Fin d) | 0 < g u} ⊆ {u | VaR P ε v < ⟪u, v⟫_ℝ} := by
      intro u hu
      simp only [Set.mem_setOf_eq]
      have h1 : supportFn U v < ⟪v, u⟫_ℝ := hsupp u hu
      have h2 : VaR P ε v ≤ supportFn U v := h v
      have h3 : ⟪v, u⟫_ℝ = ⟪u, v⟫_ℝ := real_inner_comm u v
      linarith
    have hquant := DDROFB.quantile_le P hε hε1 v
    have hAle : P {u : EuclideanSpace ℝ (Fin d) | 0 < g u} ≤ ENNReal.ofReal ε := by
      have hBfin : P {u : EuclideanSpace ℝ (Fin d) | VaR P ε v < ⟪u, v⟫_ℝ} ≠ ∞ := by
        refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
        rw [← measure_univ (μ := P)]
        exact measure_mono (Set.subset_univ _)
      calc P {u : EuclideanSpace ℝ (Fin d) | 0 < g u}
          ≤ P {u : EuclideanSpace ℝ (Fin d) | VaR P ε v < ⟪u, v⟫_ℝ} := measure_mono hAsub
        _ = ENNReal.ofReal
              (P {u : EuclideanSpace ℝ (Fin d) | VaR P ε v < ⟪u, v⟫_ℝ}).toReal :=
            (ENNReal.ofReal_toReal hBfin).symm
        _ ≤ ENNReal.ofReal ε := ENNReal.ofReal_le_ofReal hquant
    have hAle' : (P {u : EuclideanSpace ℝ (Fin d) | 0 < g u}).toReal ≤ ε := by
      have h1 := ENNReal.toReal_mono ENNReal.ofReal_ne_top hAle
      rwa [ENNReal.toReal_ofReal hε.le] at h1
    have hAle1 : P {u : EuclideanSpace ℝ (Fin d) | 0 < g u} ≤ 1 := by
      rw [← measure_univ (μ := P)]
      exact measure_mono (Set.subset_univ _)
    have hAmeas : MeasurableSet {u : EuclideanSpace ℝ (Fin d) | 0 < g u} :=
      hAopen.measurableSet
    have hAfin : P {u : EuclideanSpace ℝ (Fin d) | 0 < g u} ≠ ∞ :=
      ne_top_of_le_ne_top ENNReal.one_ne_top hAle1
    have hcompl : {u : EuclideanSpace ℝ (Fin d) | g u ≤ 0}
        = {u : EuclideanSpace ℝ (Fin d) | 0 < g u}ᶜ := by
      ext u
      simp only [Set.mem_setOf_eq, Set.mem_compl_iff, not_lt]
    rw [hcompl, measure_compl hAmeas hAfin, measure_univ,
      ENNReal.toReal_sub_of_le hAle1 ENNReal.one_ne_top, ENNReal.toReal_one]
    linarith
  · -- trivial case `ε ≥ 1`
    push_neg at hε1
    have h0 : (0 : ℝ) ≤ (P {u | g u ≤ 0}).toReal := ENNReal.toReal_nonneg
    linarith
