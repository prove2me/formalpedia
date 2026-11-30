-- Prove2me | solution 1 for Kyprianou.Ch06.WorkerC.maximumClockProportionalityFromInverse
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-29T21:29:38.958803+00:00
-- url     : https://prove2.me/submissions/835d0375-c8dc-47cd-9e23-a353c4a8704c

import Mathlib.Analysis.Complex.Exponential
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.RingTheory.FilteredAlgebra.Basic
import Definitions.hex_32.hex_d4.Def_Kyprianou_Ch06_RegularityAtFirstEntrance
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_98.hex_88.Def_Kyprianou_Ch06_RunningMaximumAndContact
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false

open Kyprianou.Ch06
open scoped Topology

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (X : NNReal → Omega → Real) (omega : Omega)
    (g g' : NNReal → NNReal)
    (hgcont : Continuous g) (hgmono : Monotone g) (hg0 : g 0 = 0)
    (hgsupp : HasLocalTimeSupportAtMaximum X (fun t _ => g t) omega)
    (hg'cont : Continuous g') (hg'mono : Monotone g') (hg'0 : g' 0 = 0)
    (hg'supp : HasLocalTimeSupportAtMaximum X (fun t _ => g' t) omega)
    (c : NNReal)
    (hinv : ∀ s : NNReal,
      (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}) : WithTop NNReal) ≠ ⊤ →
      g' (WithTop.untopD 0 (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}))) = c * s) :
    ∀ t : NNReal, g' t = c * g t := by
  -- Unpack the two support hypotheses; the dirac atom at 0 vanishes since g 0 = g' 0 = 0.
  obtain ⟨f, hf0, hfsupp⟩ := hgsupp
  obtain ⟨f', hf'0, hf'supp⟩ := hg'supp
  have hf : ∀ t, f t = (g t : Real) := hf0
  have hf' : ∀ t, f' t = (g' t : Real) := hf'0
  have hfS : f.measure.support = closure (MaximumContactTimes X omega) := by
    simp only [hg0, NNReal.coe_zero, ENNReal.ofReal_zero, zero_smul, add_zero] at hfsupp
    exact hfsupp
  have hf'S : f'.measure.support = closure (MaximumContactTimes X omega) := by
    simp only [hg'0, NNReal.coe_zero, ENNReal.ofReal_zero, zero_smul, add_zero] at hf'supp
    exact hf'supp
  -- LEMMA F (flatness transfer): if g is constant on [a, b], so is g'.
  have flat : ∀ a b : NNReal, a ≤ b → (∀ u ∈ Set.Icc a b, g u = g a) →
      ∀ u ∈ Set.Icc a b, g' u = g' a := by
    intro a b hab hconst u hu
    -- The Stieltjes measure of g puts no mass on (a, b).
    have hIoo0 : f.measure (Set.Ioo a b) = 0 := by
      have hIoc : f.measure (Set.Ioc a b) = 0 := by
        rw [f.measure_Ioc, hf b, hf a, hconst b ⟨hab, le_rfl⟩]
        simp
      exact le_antisymm ((measure_mono Set.Ioo_subset_Ioc_self).trans hIoc.le) zero_le
    -- Hence (a, b) avoids the common support, hence also the support of g'.
    have hsubsupp : Set.Ioo a b ⊆ f'.measure.supportᶜ := by
      have h1 : Set.Ioo a b ⊆ f.measure.supportᶜ :=
        Measure.subset_compl_support_of_isOpen isOpen_Ioo hIoo0
      rwa [hfS, ← hf'S] at h1
    -- Interior: g' is constant on [a, b).
    have hinter : ∀ v ∈ Set.Ico a b, g' v = g' a := by
      intro v hv
      rcases eq_or_lt_of_le hv.1 with (rfl | hav)
      · rfl
      · have hIocsub : Set.Ioc a v ⊆ f'.measure.supportᶜ :=
          fun x hx => hsubsupp ⟨hx.1, lt_of_le_of_lt hx.2 hv.2⟩
        have hIoc0 : f'.measure (Set.Ioc a v) = 0 := by
          apply le_antisymm _ zero_le
          calc f'.measure (Set.Ioc a v)
              ≤ f'.measure (f'.measure.supportᶜ) := measure_mono hIocsub
            _ = 0 := Measure.measure_compl_support
        rw [f'.measure_Ioc, hf' v, hf' a] at hIoc0
        have hle : g' v ≤ g' a := by
          have h := (ENNReal.ofReal_eq_zero).mp hIoc0
          exact_mod_cast sub_nonpos.mp h
        exact le_antisymm hle (hg'mono hv.1)
    -- Endpoint u = b by continuity of g' from the left.
    rcases eq_or_lt_of_le hu.2 with (rfl | hub')
    · rcases eq_or_lt_of_le hab with (rfl | hab')
      · rfl
      · haveI : NeBot (𝓝[Set.Iio u] u) := nhdsWithin_Iio_neBot' ⟨a, hab'⟩ le_rfl
        have hev : g' =ᶠ[𝓝[Set.Iio u] u] (fun _ => g' a) := by
          have h1 : ∀ᶠ x in 𝓝[Set.Iio u] u, x ∈ Set.Ioi a :=
            eventually_nhdsWithin_of_eventually_nhds (Ioi_mem_nhds hab')
          have h2 : ∀ᶠ x in 𝓝[Set.Iio u] u, x ∈ Set.Iio u :=
            self_mem_nhdsWithin
          filter_upwards [h1, h2] with x hx1 hx2
          exact hinter x ⟨hx1.le, hx2⟩
        have hlim : Tendsto g' (𝓝[Set.Iio u] u) (𝓝 (g' a)) :=
          Filter.Tendsto.congr' hev.symm tendsto_const_nhds
        have hlim2 : Tendsto g' (𝓝[Set.Iio u] u) (𝓝 (g' u)) :=
          (hg'cont.continuousAt).continuousWithinAt
        exact tendsto_nhds_unique hlim2 hlim
    · exact hinter u ⟨hu.1, hub'⟩
  -- Bridge between the WithTop infimum in the statement and the NNReal infimum.
  have bridge : ∀ s : NNReal, {t | s < g t}.Nonempty →
      (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}) : WithTop NNReal)
        = ((sInf {t | s < g t} : NNReal) : WithTop NNReal) := by
    intro s hs
    exact (WithTop.coe_sInf' hs ⟨0, by intro t _; exact zero_le⟩).symm
  have hne_top : ∀ s : NNReal, {t | s < g t}.Nonempty →
      (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}) : WithTop NNReal) ≠ ⊤ := by
    intro s hs htop
    rw [bridge s hs] at htop
    exact WithTop.coe_ne_top htop
  have hempty : ∀ s : NNReal, {t | s < g t} = ∅ →
      (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}) : WithTop NNReal) = ⊤ := by
    intro s hs
    rw [hs, Set.image_empty]
    exact WithTop.sInf_empty
  have htau : ∀ s : NNReal, {t | s < g t}.Nonempty →
      WithTop.untopD 0 (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}))
        = sInf {t | s < g t} := by
    intro s hs
    have hne : (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}) :
        WithTop NNReal) ≠ ⊤ := hne_top s hs
    refine le_antisymm ?_ ?_
    · exact (WithTop.untopD_le_iff hne).mpr (le_of_eq (bridge s hs))
    · exact (WithTop.le_untopD_iff (fun h => (hne h).elim)).mpr (le_of_eq (bridge s hs).symm)
  -- LEMMA I2: at a finite inverse level, g recovers the level.
  have inv_eq : ∀ s : NNReal,
      (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}) : WithTop NNReal) ≠ ⊤ →
      g (WithTop.untopD 0 (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {t | s < g t}))) = s := by
    intro s hne
    have hA : {t | s < g t}.Nonempty := by
      by_contra h
      rw [Set.not_nonempty_iff_eq_empty] at h
      exact hne (hempty s h)
    rw [htau s hA]
    set τ := sInf {t | s < g t} with hτdef
    apply le_antisymm
    · -- g τ ≤ s: else an open set argument gives a point of the set below τ.
      by_contra hlt
      push_neg at hlt
      have hτpos : 0 < τ := by
        by_contra hcon
        push_neg at hcon
        have hτ0 : τ = 0 := le_antisymm hcon zero_le
        rw [hτ0, hg0] at hlt
        exact not_lt_zero' hlt
      have hmem : {u | s < g u} ∈ 𝓝 τ := (isOpen_lt continuous_const hgcont).mem_nhds hlt
      obtain ⟨l, hlτ, hlsub⟩ := exists_Ioc_subset_of_mem_nhds hmem ⟨0, hτpos⟩
      obtain ⟨w, hlw, hwτ⟩ := exists_between hlτ
      have hwA : w ∈ {t | s < g t} := hlsub ⟨hlw, hwτ.le⟩
      exact (lt_irrefl τ) (lt_of_le_of_lt (csInf_le' hwA) hwτ)
    · -- s ≤ g τ: else points of the set close above τ land in the open set {g < s}.
      by_contra hlt
      push_neg at hlt
      have hmem : {u | g u < s} ∈ 𝓝 τ := (isOpen_lt hgcont continuous_const).mem_nhds hlt
      obtain ⟨δ, hτδ, hδsub⟩ := exists_Ico_subset_of_mem_nhds hmem ⟨τ + 1, lt_add_one τ⟩
      obtain ⟨w, hwA, hwδ⟩ := exists_lt_of_csInf_lt hA hτδ
      have hτw : τ ≤ w := csInf_le' hwA
      have hwlt : g w < s := hδsub ⟨hτw, hwδ⟩
      exact (not_lt_of_ge (le_of_lt hwlt)) hwA
  -- MAIN
  intro t
  by_cases hs0 : g t = 0
  · -- Level 0: g vanishes on [0, t], so does g' by flatness.
    have hconst : ∀ u ∈ Set.Icc 0 t, g u = g 0 := by
      intro u hu
      have hle : g u ≤ 0 := hs0 ▸ hgmono hu.2
      rw [le_antisymm hle zero_le, hg0]
    have h := flat 0 t zero_le hconst t ⟨zero_le, le_rfl⟩
    rw [h, hg'0, hs0, mul_zero]
  · have hspos : 0 < g t := lt_of_le_of_ne zero_le (Ne.symm hs0)
    by_cases hcase : (sInf ((fun t : NNReal => (t : WithTop NNReal)) '' {u | g t < g u}) :
        WithTop NNReal) = ⊤
    · -- Case B: the level g t is never exceeded; approximate from below by r n ↑ g t.
      set r : ℕ → NNReal := fun n => g t * ((n : NNReal) / ((n : NNReal) + 1)) with hr_def
      have hrlt : ∀ n, r n < g t := by
        intro n
        have h1 : (n : NNReal) / ((n : NNReal) + 1) < 1 := by
          rw [div_lt_one (by positivity)]
          exact lt_add_one _
        calc r n = g t * ((n : NNReal) / ((n : NNReal) + 1)) := rfl
          _ < g t * 1 := mul_lt_mul_of_pos_left h1 hspos
          _ = g t := mul_one _
      have hrmono : Monotone r := by
        intro m n hmn
        have hcast : (m : NNReal) / ((m : NNReal) + 1) ≤ (n : NNReal) / ((n : NNReal) + 1) := by
          rw [← NNReal.coe_le_coe]
          push_cast
          have e1 : ∀ k : ℕ, (k : ℝ) / ((k : ℝ) + 1) = 1 - 1 / ((k : ℝ) + 1) := by
            intro k
            have hk : ((k : ℝ) + 1) ≠ 0 := by positivity
            field_simp
            ring
          rw [e1 m, e1 n]
          have hmn' : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast hmn
          have hle : 1 / ((n : ℝ) + 1) ≤ 1 / ((m : ℝ) + 1) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
          linarith
        exact mul_le_mul_of_nonneg_left hcast zero_le
      have hrlim : Tendsto r atTop (𝓝 (g t)) := by
        rw [← NNReal.tendsto_coe]
        have hfrac : Tendsto (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1)) atTop (𝓝 1) := by
          have heq : (fun n : ℕ => (n : ℝ) / ((n : ℝ) + 1))
              = (fun n : ℕ => 1 - 1 / ((n : ℝ) + 1)) := by
            funext n
            have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
            field_simp
            ring
          rw [heq]
          have h0 : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
            tendsto_one_div_add_atTop_nhds_zero_nat
          simpa using tendsto_const_nhds.sub h0
        have hmul : Tendsto (fun n : ℕ => (g t : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)))
            atTop (𝓝 (g t : ℝ)) := by
          simpa using tendsto_const_nhds.mul hfrac
        exact hmul.congr (fun n => by simp [hr_def])
      set τn : ℕ → NNReal := fun n => sInf {u | r n < g u} with hτn_def
      have hτn_le : ∀ n, τn n ≤ t := fun n => csInf_le' (hrlt n)
      have hτn_mono : Monotone τn := by
        intro m n hmn
        apply le_csInf ⟨t, hrlt n⟩
        intro u hu
        apply csInf_le'
        exact lt_of_le_of_lt (hrmono hmn) hu
      have hgτn : ∀ n, g (τn n) = r n := by
        intro n
        have h := inv_eq (r n) (hne_top (r n) ⟨t, hrlt n⟩)
        rwa [htau (r n) ⟨t, hrlt n⟩] at h
      have hg'τn : ∀ n, g' (τn n) = c * r n := by
        intro n
        have h := hinv (r n) (hne_top (r n) ⟨t, hrlt n⟩)
        rwa [htau (r n) ⟨t, hrlt n⟩] at h
      set τstar := ⨆ n, τn n with hτstar_def
      have hτlim : Tendsto τn atTop (𝓝 τstar) :=
        tendsto_atTop_ciSup hτn_mono ⟨t, by rintro _ ⟨n, rfl⟩; exact hτn_le n⟩
      have hτstar_le : τstar ≤ t := ciSup_le hτn_le
      have hgτstar : g τstar = g t := by
        have h1 : Tendsto (fun n => g (τn n)) atTop (𝓝 (g τstar)) :=
          (hgcont.continuousAt).tendsto.comp hτlim
        have h2 : Tendsto (fun n => g (τn n)) atTop (𝓝 (g t)) :=
          hrlim.congr' (Filter.Eventually.of_forall fun n => (hgτn n).symm)
        exact tendsto_nhds_unique h1 h2
      have hg'τstar : g' τstar = c * g t := by
        have h1 : Tendsto (fun n => g' (τn n)) atTop (𝓝 (g' τstar)) :=
          (hg'cont.continuousAt).tendsto.comp hτlim
        have hmul : Tendsto (fun n => c * r n) atTop (𝓝 (c * g t)) :=
          tendsto_const_nhds.mul hrlim
        have h2 : Tendsto (fun n => g' (τn n)) atTop (𝓝 (c * g t)) :=
          hmul.congr' (Filter.Eventually.of_forall fun n => (hg'τn n).symm)
        exact tendsto_nhds_unique h1 h2
      have hconstB : ∀ u ∈ Set.Icc τstar t, g u = g τstar := by
        intro u hu
        apply le_antisymm _ (hgmono hu.1)
        rw [hgτstar]
        exact hgmono hu.2
      have hflat := flat τstar t hτstar_le hconstB t ⟨hτstar_le, le_rfl⟩
      rw [hflat, hg'τstar]
    · -- Case A: the inverse level is finite.
      have hA : {u | g t < g u}.Nonempty := by
        by_contra h
        rw [Set.not_nonempty_iff_eq_empty] at h
        exact hcase (hempty (g t) h)
      have hI2 : g (sInf {u | g t < g u}) = g t := by
        have h := inv_eq (g t) hcase
        rwa [htau (g t) hA] at h
      have htτ : t ≤ sInf {u | g t < g u} := by
        by_contra h
        push_neg at h
        obtain ⟨u, huA, hut⟩ := exists_lt_of_csInf_lt hA h
        exact (not_le_of_gt huA) (hgmono hut.le)
      have hconst : ∀ u ∈ Set.Icc t (sInf {u | g t < g u}), g u = g t := by
        intro u hu
        apply le_antisymm _ (hgmono hu.1)
        rw [← hI2]
        exact hgmono hu.2
      have hflat := flat t (sInf {u | g t < g u}) htτ hconst (sInf {u | g t < g u})
        ⟨htτ, le_rfl⟩
      have hinv' := hinv (g t) hcase
      rw [htau (g t) hA] at hinv'
      rw [← hflat, hinv']
