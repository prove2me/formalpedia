-- Prove2me | solution 1 for Kyprianou.Ch07.regularVariationConvolutionStepLiminf
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-30T12:18:04.706314+00:00
-- url     : https://prove2.me/submissions/5f403290-52f9-4695-a8a5-fc4e429c6f91

import Mathlib
import Definitions.hex_41.hex_9e.Def_Kyprianou_Ch05_RegularVariation
import Definitions.hex_49.hex_99.Def_Kyprianou_Ch07_ConvolutionLargeJumpLaw
import Theorems.hex_7f.hex_3d.Thm_Kyprianou_Ch07_convolutionPowerOne
import Theorems.hex_98.hex_86.Thm_Kyprianou_Ch07_convolutionPowerProbability
import Theorems.hex_23.hex_85.Thm_Kyprianou_Ch07_convolutionPowerTailRecursion
import Theorems.hex_a5.hex_59.Thm_Kyprianou_Ch07_largeJumpNormalisedLawMassOne
import Theorems.hex_ab.hex_96.Thm_Kyprianou_Ch07_largeJumpNormalisedLawNoSmallJumps
import Theorems.hex_91.hex_ee.Thm_Kyprianou_Ch07_largeJumpNormalisedLawTailAboveOne
open MeasureTheory Filter
open scoped ENNReal
set_option autoImplicit false

theorem solution
    (PiH : Measure Real) (alpha : Real)
    (hAlpha : 0 < alpha)
    (hPositiveJumpSupport : PiH (Set.Iic (0 : Real)) = 0)
    (hLargeFinite : PiH (Set.Ioi (1 : Real)) < ⊤)
    (hLargePositive : 0 < PiH (Set.Ioi (1 : Real)))
    (hRegular : Kyprianou.Ch05.RegularlyVaryingAtInfinity
      (fun x : Real => (PiH (Set.Ioi x)).toReal) (-alpha))
    (n : Nat) (hn : 2 ≤ n)
    (hConv : Tendsto (fun x : Real =>
        ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi x)).toReal /
          (((n : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal))
        atTop (nhds (1 : Real)))
    (ε : Real) (hε : 0 < ε) :
    ∀ᶠ x : Real in atTop,
      1 - ε ≤ ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x)).toReal /
        (((n + 1 : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) := by
  haveI : IsProbabilityMeasure (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) :=
    ⟨Kyprianou.Ch07.largeJumpNormalisedLawMassOne PiH hLargeFinite hLargePositive⟩
  haveI : IsProbabilityMeasure (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) :=
    Kyprianou.Ch07.convolutionPowerProbability _ _
  haveI : IsProbabilityMeasure (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) :=
    Kyprianou.Ch07.convolutionPowerProbability _ _
  -- PiH tail: positive and finite above 1, straight from the RV hypothesis.
  have hPi_pos : ∀ x : Real, 0 < x → 0 < PiH (Set.Ioi x) :=
    fun x hx => (ENNReal.toReal_pos_iff.mp (hRegular.1 x hx)).1
  have hPi_fin : ∀ x : Real, 1 ≤ x → PiH (Set.Ioi x) < ⊤ := by
    intro x hx
    exact lt_of_le_of_lt (measure_mono (Set.Ioi_subset_Ioi hx)) hLargeFinite
  -- The normalised law at level 1 is exactly 1.
  have hνone : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (1 : Real)) = 1 := by
    rw [Kyprianou.Ch07.largeJumpNormalisedLawTailAboveOne PiH 1 le_rfl]
    exact ENNReal.inv_mul_cancel (hPi_pos 1 one_pos).ne' hLargeFinite.ne
  -- The normalised law has strictly positive tail at every positive level.
  have hνpos : ∀ x : Real, 0 < x → 0 < (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x) := by
    intro x hx
    by_cases h1 : (1 : Real) ≤ x
    · have h3 : (0 : Real) < ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := by
        rw [Kyprianou.Ch07.largeJumpNormalisedLawTailAboveOne PiH x h1, ENNReal.toReal_mul]
        exact mul_pos
          (ENNReal.toReal_pos (ENNReal.inv_ne_zero.mpr hLargeFinite.ne)
            (ENNReal.inv_ne_top.mpr (hPi_pos 1 one_pos).ne'))
          (hRegular.1 x hx)
      exact (ENNReal.toReal_pos_iff.mp h3).1
    · have h1' : x < 1 := not_le.mp h1
      have hle : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (1 : Real)) ≤
          (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x) :=
        measure_mono (Set.Ioi_subset_Ioi h1'.le)
      rw [hνone] at hle
      exact lt_of_lt_of_le one_pos hle
  have hν0 : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Iic (0 : Real)) = 0 :=
    measure_mono_null (Set.Iic_subset_Iic.mpr zero_le_one)
      (Kyprianou.Ch07.largeJumpNormalisedLawNoSmallJumps PiH)
  -- Every positive convolution power of ν also puts no mass on (-∞, 0].
  have hpow0 : ∀ k : Nat,
      (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)) (Set.Iic (0 : Real)) = 0 := by
    intro k
    induction k with
    | zero =>
      rw [show (0 + 1 : Nat) = 1 from rfl, Kyprianou.Ch07.convolutionPowerOne]
      exact hν0
    | succ k ih =>
      haveI : IsProbabilityMeasure
          (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)) :=
        Kyprianou.Ch07.convolutionPowerProbability _ _
      have hdef : Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1 + 1)
          = Kyprianou.Ch07.sumConvolution (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1))
              (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) := rfl
      rw [hdef]
      unfold Kyprianou.Ch07.sumConvolution
      have hmeas : Measurable (fun z : Real × Real => z.1 + z.2) :=
        measurable_fst.add measurable_snd
      rw [Measure.map_apply hmeas measurableSet_Iic]
      have hsub : (fun z : Real × Real => z.1 + z.2) ⁻¹' Set.Iic (0 : Real)
          ⊆ (Set.Iic (0 : Real) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic (0 : Real)) := by
        intro z hz
        simp only [Set.mem_preimage, Set.mem_Iic] at hz
        by_cases h1 : z.1 ≤ 0
        · exact Set.mem_union_left _ (Set.mk_mem_prod h1 (Set.mem_univ z.2))
        · have h2 : z.2 ≤ 0 := by push_neg at h1; linarith
          exact Set.mem_union_right _ (Set.mk_mem_prod (Set.mem_univ z.1) h2)
      have hle : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)).prod
            (Kyprianou.Ch07.largeJumpNormalisedLaw PiH))
            ((fun z : Real × Real => z.1 + z.2) ⁻¹' Set.Iic (0 : Real))
          ≤ (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)) (Set.Iic (0 : Real))
              * (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) Set.univ
            + (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)) Set.univ
              * (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Iic (0 : Real)) := by
        calc ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)).prod
              (Kyprianou.Ch07.largeJumpNormalisedLaw PiH))
              ((fun z : Real × Real => z.1 + z.2) ⁻¹' Set.Iic (0 : Real))
            ≤ ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)).prod
                (Kyprianou.Ch07.largeJumpNormalisedLaw PiH))
                ((Set.Iic (0 : Real) ×ˢ Set.univ) ∪ (Set.univ ×ˢ Set.Iic (0 : Real))) :=
              measure_mono hsub
          _ ≤ ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)).prod
                (Kyprianou.Ch07.largeJumpNormalisedLaw PiH)) (Set.Iic (0 : Real) ×ˢ Set.univ)
              + ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)).prod
                (Kyprianou.Ch07.largeJumpNormalisedLaw PiH)) (Set.univ ×ˢ Set.Iic (0 : Real)) :=
              measure_union_le _ _
          _ ≤ (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)) (Set.Iic (0 : Real))
                * (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) Set.univ
              + (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (k + 1)) Set.univ
                * (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Iic (0 : Real)) :=
              add_le_add (Measure.prod_prod_le _ _) (Measure.prod_prod_le _ _)
      simp only [measure_univ, ih, hν0, zero_mul, mul_zero, add_zero] at hle
      exact le_antisymm hle bot_le
  have hμ0 : (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Iic (0 : Real)) = 0 := by
    have h := hpow0 (n - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n)] at h
  -- The n-fold tail tends to zero along natural levels (continuity from above).
  have hanti : Antitone (fun k : Nat => Set.Ioi (k : Real)) :=
    fun a b hab => Set.Ioi_subset_Ioi (by exact_mod_cast hab)
  have hInter : ⋂ k : Nat, Set.Ioi (k : Real) = ∅ := by
    rw [Set.eq_empty_iff_forall_notMem]
    intro y hy
    rw [Set.mem_iInter] at hy
    have h := hy (⌊y⌋₊ + 1)
    simp only [Set.mem_Ioi] at h
    have h2 := Nat.lt_floor_add_one y
    push_cast at h
    linarith
  have hT0enn : Tendsto
      (fun k : Nat => (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (k : Real)))
      atTop (nhds 0) := by
    have h : Tendsto
        (fun k : Nat => (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (k : Real)))
        atTop (nhds ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
          (⋂ k : Nat, Set.Ioi (k : Real)))) :=
      MeasureTheory.tendsto_measure_iInter_atTop
        (μ := Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        (s := fun k : Nat => Set.Ioi (k : Real))
        (fun k => measurableSet_Ioi.nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    rwa [hInter, measure_empty] at h
  have hT0 : Tendsto
      (fun k : Nat => ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        (Set.Ioi (k : Real))).toReal) atTop (nhds 0) := by
    have h := (ENNReal.continuousAt_toReal (show (0 : ℝ≥0∞) ≠ ∞ by simp)).tendsto.comp hT0enn
    simpa only [Function.comp_def, ENNReal.toReal_zero] using h
  -- Choose a level A ≥ 1 where the n-fold tail is below ε/2.
  obtain ⟨K, hK⟩ := (Metric.tendsto_atTop.mp hT0) (ε / 2) (half_pos hε)
  set A : Real := max (K : Real) 1 with hAdef
  have hA1 : (1 : Real) ≤ A := le_max_right _ _
  have hAK : (K : Real) ≤ A := le_max_left _ _
  have hTA : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)).toReal < ε / 2 := by
    have hdist := hK K le_rfl
    rw [Real.dist_eq, sub_zero] at hdist
    have hlt : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        (Set.Ioi (K : Real))).toReal < ε / 2 := (abs_lt.mp hdist).2
    have hmono : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)).toReal
        ≤ ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi (K : Real))).toReal :=
      (ENNReal.toReal_le_toReal (measure_ne_top _ _) (measure_ne_top _ _)).mpr
        (measure_mono (Set.Ioi_subset_Ioi hAK))
    exact lt_of_le_of_lt hmono hlt
  -- Main estimate at each large x.
  have hmain : ∀ x : Real, A ≤ x →
      ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x)).toReal
        ≥ ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal
            * (1 - ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)).toReal)
          + ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi x)).toReal := by
    intro x hxA
    have hx1 : (1 : Real) ≤ x := le_trans hA1 hxA
    have hrec := Kyprianou.Ch07.convolutionPowerTailRecursion (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n x
    -- Region decomposition of the recursion integral.
    have hunion : ∫⁻ a in (Set.Ioc 0 A ∪ Set.Ioi x),
          (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
          ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        = ∫⁻ a in Set.Ioc 0 A, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
          + ∫⁻ a in Set.Ioi x, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) :=
      lintegral_union measurableSet_Ioi (Set.disjoint_left.mpr (by
        intro a ha1 ha2
        simp only [Set.mem_Ioc] at ha1
        simp only [Set.mem_Ioi] at ha2
        linarith))
    have hge : ∫⁻ a in Set.Ioc 0 A, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
          + ∫⁻ a in Set.Ioi x, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        ≤ (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x) := by
      have hmono : ∫⁻ a in (Set.Ioc 0 A ∪ Set.Ioi x),
            (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
          ≤ ∫⁻ a, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) := by
        have h := lintegral_mono_set (μ := Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
          (f := fun a => (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a)))
          (Set.subset_univ (Set.Ioc 0 A ∪ Set.Ioi x))
        rwa [Measure.restrict_univ] at h
      rw [← hunion]
      exact le_trans hmono (le_of_eq hrec.symm)
    -- Region 1: on (0, A] the integrand is at least the tail at x.
    have hreg1 : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)
          * ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioc 0 A))
        ≤ ∫⁻ a in Set.Ioc 0 A, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) := by
      rw [← setLIntegral_const]
      apply lintegral_mono_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with a ha
      simp only [Set.mem_Ioc] at ha
      exact measure_mono (Set.Ioi_subset_Ioi (by linarith [ha.1.le]))
    -- Region 2: on (x, ∞) the integrand is exactly 1.
    have hreg2 : ∫⁻ a in Set.Ioi x, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a))
            ∂(Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        = (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi x) := by
      have hconst : ∀ a ∈ Set.Ioi x, (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a)) = 1 := by
        intro a ha
        simp only [Set.mem_Ioi] at ha
        apply le_antisymm prob_le_one
        have hle : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (1 : Real))
            ≤ (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi (x - a)) :=
          measure_mono (Set.Ioi_subset_Ioi (by linarith : x - a ≤ 1))
        rwa [hνone] at hle
      rw [setLIntegral_congr_fun measurableSet_Ioi hconst, setLIntegral_const]
      simp
    -- The mass of (0, A] under the n-fold law is 1 minus its tail at A.
    have hIoc : (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioc 0 A)
        = 1 - (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A) := by
      have hcompl : (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Iic A)
          = 1 - (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A) := by
        have h : (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)ᶜ
            = (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) Set.univ
              - (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A) :=
          measure_compl measurableSet_Ioi (measure_ne_top _ _)
        rwa [Set.compl_Ioi, measure_univ] at h
      have hunion2 : Set.Iic A = Set.Iic (0 : Real) ∪ Set.Ioc 0 A := by
        ext y
        simp only [Set.mem_Iic, Set.mem_union, Set.mem_Ioc]
        constructor
        · intro h
          by_cases hy : y ≤ 0
          · exact Or.inl hy
          · exact Or.inr ⟨by linarith, h⟩
        · intro h
          rcases h with h | h
          · linarith [h, hA1]
          · exact h.2
      have h2 : (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Iic A)
          = (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioc 0 A) := by
        conv_lhs => rw [hunion2]
        rw [measure_union (Set.disjoint_left.mpr (by
          intro a ha1 ha2
          simp only [Set.mem_Iic] at ha1
          simp only [Set.mem_Ioc] at ha2
          linarith)) measurableSet_Ioc, hμ0, zero_add]
      rw [h2] at hcompl
      exact hcompl
    -- Combine in ℝ≥0∞ and push toReal through.
    have hcomb : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)
          * (1 - (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A))
          + (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi x)
        ≤ (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x) := by
      rw [← hIoc, ← hreg2]
      exact le_trans (add_le_add hreg1 le_rfl) hge
    have hfin1 : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)
          * (1 - (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)) ≠ ⊤ := by
      apply ne_top_of_le_ne_top ENNReal.one_ne_top
      calc (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)
            * (1 - (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A))
          ≤ 1 * 1 := mul_le_mul prob_le_one tsub_le_self bot_le bot_le
        _ = 1 := mul_one 1
    have hfin2 : (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi x) ≠ ⊤ :=
      measure_ne_top _ _
    have hRHSfin : (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x) ≠ ⊤ :=
      measure_ne_top _ _
    have hLHSfin : (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)
          * (1 - (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A))
          + (Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi x) ≠ ⊤ :=
      ne_top_of_le_ne_top hRHSfin hcomb
    have h := (ENNReal.toReal_le_toReal hLHSfin hRHSfin).mpr hcomb
    rw [ENNReal.toReal_add hfin1 hfin2, ENNReal.toReal_mul,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at h
    exact h
  -- Final assembly.
  obtain ⟨N, hN⟩ := (Metric.tendsto_atTop.mp hConv) (ε / 2) (half_pos hε)
  filter_upwards [eventually_ge_atTop (max A N)] with x hx
  have hxA : A ≤ x := le_trans (le_max_left A N) hx
  have hxdist := hN x (le_trans (le_max_right A N) hx)
  have hx1 : (1 : Real) ≤ x := le_trans hA1 hxA
  have hFx : (0 : Real) < ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal :=
    ENNReal.toReal_pos (hνpos x (by linarith)).ne' (measure_ne_top _ _)
  have hnR : (0 : Real) < ((n : Nat) : Real) := by exact_mod_cast (by omega : 0 < n)
  have hnp1 : (0 : Real) < (((n + 1 : Nat) : Real)) := by
    have : ((n + 1 : Nat) : Real) = (n : Real) + 1 := by push_cast; ring
    rw [this]; linarith
  rw [Real.dist_eq] at hxdist
  have hratio : ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi x)).toReal
      ≥ (1 - ε / 2) * (((n : Nat) : Real)
          * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) := by
    have hpos : (0 : Real) < ((n : Nat) : Real)
        * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal := mul_pos hnR hFx
    have h2 : (1 - ε / 2) ≤ ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n)
        (Set.Ioi x)).toReal
        / (((n : Nat) : Real) * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal) := by
      have h := (abs_lt.mp hxdist).1
      linarith
    exact (le_div_iff₀ hpos).mp h2
  have hcast : (((n + 1 : Nat) : Real)) = (n : Real) + 1 := by push_cast; ring
  have hgoal : (1 - ε) * ((((n + 1 : Nat) : Real))
        * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal)
      ≤ ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (n + 1)) (Set.Ioi x)).toReal := by
    have h1 : ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal
          * (1 - ((Kyprianou.Ch07.convolutionPower (Kyprianou.Ch07.largeJumpNormalisedLaw PiH) n) (Set.Ioi A)).toReal)
        ≥ ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal * (1 - ε / 2) :=
      mul_le_mul_of_nonneg_left (by linarith [hTA]) ENNReal.toReal_nonneg
    have hnn1 : (0 : Real) ≤ (n : Real) + 1 := by linarith [hnR]
    have hprod : (0 : Real) ≤ ((n : Real) + 1)
        * ((Kyprianou.Ch07.largeJumpNormalisedLaw PiH) (Set.Ioi x)).toReal :=
      mul_nonneg hnn1 hFx.le
    rw [hcast]
    nlinarith [hmain x hxA, h1, hratio, hFx, hnR, hε, hprod]
  exact (le_div_iff₀ (mul_pos hnp1 hFx)).mpr hgoal
