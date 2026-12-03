-- Prove2me | solution 1 for Kyprianou.Ch06.Bridges.shiftedCanonicalTailConfigurationV5
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T06:40:49.7233+00:00
-- url     : https://prove2.me/submissions/c09ecb4c-6c65-42d3-92d3-8d6521d1074f
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_6b.hex_3b.Def_Kyprianou_Ch06_CanonicalExcursionMarksAndConfigurationV2
import Definitions.hex_e1.hex_30.Def_Kyprianou_Ch06_RealLevyLawAndRegularityIntegrals
import Definitions.hex_18.hex_26.Def_Kyprianou_Ch06_AdmissibleLocalTime
import Definitions.hex_db.hex_b0.Def_Kyprianou_Ch02_AbstractPoissonRandomMeasureV8
import Mathlib.Analysis.SpecificLimits.Basic
import Definitions.hex_45.hex_d0.Def_Kyprianou_Ch06_Bridges_canonicalStateFromTripleV3
import Theorems.hex_7c.hex_08.Thm_shiftedCanonicalConfigurationFromLevelV5
open MeasureTheory Filter
open scoped NNReal ENNReal
set_option autoImplicit false
open Kyprianou.Ch06 Set
open Kyprianou.Ch06.Bridges

theorem solution
    {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (X : NNReal → Omega → Real) (F : NNReal → MeasurableSpace Omega)
    (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hLocal : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hRegular : ∀ᵐ w ∂P,
      Continuous (fun t : NNReal => L t w) ∧ L 0 w = 0)
    (hMesh : ∀ s : NNReal, ∀ᵐ w ∂P,
      Tendsto (fun n : Nat => excursionInverseClockV2 L
        (s + 1 / ((n : NNReal) + 1)) w) atTop
        (nhds (excursionInverseClockV2 L s w)))
    (s : NNReal) :
    ∀ᵐ w ∂P, excursionInverseClockV2 L s w ≠ ⊤ →
      (canonicalStateFromTripleV3
        (ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w)).2.2 =
      (((preterminalExcursionConfigurationV2 X L w).restrict
        {a : NNReal × ExcursionMarkV2 | s < a.1}).map
          (fun a => (a.1 - s, a.2))) := by
  rcases hLocal with
    ⟨_, _, _, hLocalPaths, _, _, _, _⟩
  have hMonoAE : ∀ᵐ w ∂P, Monotone (fun t : NNReal => L t w) := by
    filter_upwards [hLocalPaths] with w hw
    exact hw.2.1
  have hSupportAE : ∀ᵐ w ∂P, HasLocalTimeSupportAtMaximum X L w := by
    filter_upwards [hLocalPaths] with w hw
    exact hw.2.2
  classical
  filter_upwards [hRegular, hMesh s, hMonoAE, hSupportAE]
    with w hwRegular hwMesh hwMono hwSupport
  rcases hwRegular with ⟨hCont, hZero⟩
  intro hFinite
  let T : NNReal := (excursionInverseClockV2 L s w).untopD 0
  have hTau : excursionInverseClockV2 L s w = (T : WithTop NNReal) := by
    obtain ⟨u, hu⟩ := WithTop.ne_top_iff_exists.mp hFinite
    dsimp [T]
    rw [← hu]
    rfl
  have hMeshT : Tendsto
      (fun n : Nat => excursionInverseClockV2 L
        (s + 1 / ((n : NNReal) + 1)) w) atTop
      (nhds (T : WithTop NNReal)) := by
    simpa [hTau] using hwMesh
  have hden : Tendsto (fun n : Nat => (n : NNReal) + 1) atTop atTop := by
    refine Filter.tendsto_atTop.2 ?_
    intro b
    obtain ⟨N, hN⟩ := exists_nat_gt b
    refine Filter.eventually_atTop.2 ⟨N, ?_⟩
    intro n hn
    have hncast : (N : NNReal) ≤ n := Nat.cast_le.mpr hn
    have hn1 : (n : NNReal) ≤ (n : NNReal) + 1 :=
      le_add_of_nonneg_right (show (0 : NNReal) ≤ 1 by positivity)
    exact le_of_lt (lt_of_lt_of_le hN (le_trans hncast hn1))
  have hinv : Tendsto
      (fun n : Nat => (1 : NNReal) / ((n : NNReal) + 1))
      atTop (nhds 0) := by
    simpa [one_div, Function.comp_def] using
      (tendsto_inv_atTop_zero.comp hden)
  have hqPlus : Tendsto (fun n : Nat => T + 1 / ((n : NNReal) + 1))
      atTop (nhds T) := by
    simpa using tendsto_const_nhds.add hinv
  have hAtLevel : L T w = s := by
    have hUpper : L T w ≤ s := by
      by_contra h
      have hgt : s < L T w := lt_of_not_ge h
      by_cases hTzero : T = 0
      · have hfalse : False := by
          rw [hTzero, hZero] at hgt
          exact (not_lt_of_ge (show (0 : NNReal) ≤ s by positivity)) hgt
        exact hfalse.elim
      · have hTpos : 0 < T := lt_of_le_of_ne (by positivity) (Ne.symm hTzero)
        have hfac : Tendsto
            (fun n : Nat => (1 : NNReal) - 1 / ((n : NNReal) + 1))
            atTop (nhds 1) := by
          simpa using tendsto_const_nhds.sub hinv
        have hqMinus : Tendsto
            (fun n : Nat => T * ((1 : NNReal) - 1 / ((n : NNReal) + 1)))
            atTop (nhds T) := by
          simpa using tendsto_const_nhds.mul hfac
        have hnear : ∀ᶠ t : NNReal in nhds T, s < L t w :=
          hCont.continuousAt.eventually (Ioi_mem_nhds hgt)
        have hLq : ∀ᶠ n : Nat in atTop,
            s < L (T * ((1 : NNReal) - 1 / ((n : NNReal) + 1))) w :=
          hqMinus.eventually hnear
        obtain ⟨N, hN⟩ := eventually_atTop.1 hLq
        have he : 0 < (1 : NNReal) / ((N : NNReal) + 1) := by positivity
        have heLe : (1 : NNReal) / ((N : NNReal) + 1) ≤ 1 := by
          simpa using one_div_le_one_div_of_le
            (show (1 : NNReal) ≤ (N : NNReal) + 1 by nlinarith)
        have hcancel := tsub_add_cancel_of_le heLe
        have hfaclt :
            (1 : NNReal) - 1 / ((N : NNReal) + 1) < 1 := by
          apply lt_of_le_of_ne tsub_le_self
          intro heq
          rw [heq] at hcancel
          have : (1 : NNReal) / ((N : NNReal) + 1) = 0 := by nlinarith
          exact (ne_of_gt he) this
        have htT : T * ((1 : NNReal) - 1 / ((N : NNReal) + 1)) < T :=
          by simpa using mul_lt_mul_of_pos_left hfaclt hTpos
        have hclock : excursionInverseClockV2 L s w ≤
            ((T * ((1 : NNReal) - 1 / ((N : NNReal) + 1)) : NNReal) : WithTop NNReal) := by
          unfold excursionInverseClockV2
          exact sInf_le ⟨_, hN N le_rfl, rfl⟩
        rw [hTau] at hclock
        exact (not_lt_of_ge (WithTop.coe_le_coe.mp hclock)) htT
    have hLower : s ≤ L T w := by
      by_contra h
      have hLT : L T w < s := lt_of_not_ge h
      have hnear : ∀ᶠ t : NNReal in nhds T, L t w < s :=
        hCont.continuousAt.eventually (Iio_mem_nhds hLT)
      have hLq : ∀ᶠ n : Nat in atTop,
          L (T + 1 / ((n : NNReal) + 1)) w < s := hqPlus.eventually hnear
      obtain ⟨N, hN⟩ := eventually_atTop.1 hLq
      let U : NNReal := T + 1 / ((N : NNReal) + 1)
      have hTU : T < U := by
        dsimp [U]
        exact lt_add_of_pos_right _ (by positivity)
      have hLU : L U w < s := by
        simpa [U] using hN N le_rfl
      have hbound (n : Nat) :
          (U : WithTop NNReal) ≤
            excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w := by
        unfold excursionInverseClockV2
        apply le_sInf
        intro z hz
        rcases hz with ⟨t, ht, rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra hnot
        have htt : t < U := lt_of_not_ge hnot
        have hLt : L t w < s := lt_of_le_of_lt (hwMono htt.le) hLU
        have hsle : s ≤ s + 1 / ((n : NNReal) + 1) :=
          le_add_of_nonneg_right (by positivity)
        exact (not_lt_of_ge hsle) (lt_trans ht hLt)
      have hnearT : ∀ᶠ n : Nat in atTop,
          excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w <
            (U : WithTop NNReal) := by
        have hTlt : (T : WithTop NNReal) < (U : WithTop NNReal) :=
          WithTop.coe_lt_coe.mpr hTU
        exact hMeshT.eventually (Iio_mem_nhds hTlt)
      have hallT : ∀ᶠ n : Nat in atTop,
          (U : WithTop NNReal) ≤
            excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w :=
        Filter.Eventually.of_forall hbound
      obtain ⟨n, hlt, hge⟩ := (hnearT.and hallT).exists
      exact (not_lt_of_ge hge) hlt
    have hLower : s ≤ L T w := by
      by_contra h
      have hLT : L T w < s := lt_of_not_ge h
      have hnear : ∀ᶠ t : NNReal in nhds T, L t w < s :=
        hCont.continuousAt.eventually (Iio_mem_nhds hLT)
      have hLq : ∀ᶠ n : Nat in atTop,
          L (T + 1 / ((n : NNReal) + 1)) w < s := hqPlus.eventually hnear
      obtain ⟨N, hN⟩ := eventually_atTop.1 hLq
      let U : NNReal := T + 1 / ((N : NNReal) + 1)
      have hTU : T < U := by
        dsimp [U]
        exact lt_add_of_pos_right _ (by positivity)
      have hLU : L U w < s := by
        simpa [U] using hN N le_rfl
      have hbound (n : Nat) :
          (U : WithTop NNReal) ≤
            excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w := by
        unfold excursionInverseClockV2
        apply le_sInf
        intro z hz
        rcases hz with ⟨t, ht, rfl⟩
        apply WithTop.coe_le_coe.mpr
        by_contra hnot
        have htt : t < U := lt_of_not_ge hnot
        have hLt : L t w < s := lt_of_le_of_lt (hwMono htt.le) hLU
        have hsle : s ≤ s + 1 / ((n : NNReal) + 1) :=
          le_add_of_nonneg_right (by positivity)
        exact (not_lt_of_ge hsle) (lt_trans ht hLt)
      have hnearT : ∀ᶠ n : Nat in atTop,
          excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w <
            (U : WithTop NNReal) := by
        have hTlt : (T : WithTop NNReal) < (U : WithTop NNReal) :=
          WithTop.coe_lt_coe.mpr hTU
        exact hMeshT.eventually (Iio_mem_nhds hTlt)
      have hallT : ∀ᶠ n : Nat in atTop,
          (U : WithTop NNReal) ≤
            excursionInverseClockV2 L (s + 1 / ((n : NNReal) + 1)) w :=
        Filter.Eventually.of_forall hbound
      obtain ⟨n, hlt, hge⟩ := (hnearT.and hallT).exists
      exact (not_lt_of_ge hge) hlt
    exact le_antisymm hUpper hLower
  have hShiftedTriple :
      ShiftedLocalTimeTriple X L (excursionInverseClockV2 L s) w =
        ShiftedLocalTimeTriple X L (fun _ => (T : WithTop NNReal)) w := by
    unfold ShiftedLocalTimeTriple
    rw [hTau]
  rw [hShiftedTriple]
  exact shiftedCanonicalConfigurationFromLevelV5 X L w s T hCont hwMono
    hwSupport hAtLevel
