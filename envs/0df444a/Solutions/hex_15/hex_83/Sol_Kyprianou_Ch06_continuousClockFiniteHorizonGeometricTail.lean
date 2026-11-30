-- Prove2me | solution 1 for Kyprianou.Ch06.continuousClockFiniteHorizonGeometricTail
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-29T21:12:24.050052+00:00
-- url     : https://prove2.me/submissions/f3aa4643-0614-40cc-9157-d99a6e4dde9a

import Theorems.hex_b0.hex_30.Thm_Kyprianou_Ch06_continuousInverseFiniteHorizonTailSubmultiplicative
import Theorems.hex_c5.hex_7f.Thm_Kyprianou_Ch06_WorkerC_continuousInverseRestart
import Mathlib.Tactic
open MeasureTheory Filter Set Kyprianou.Ch06
open scoped NNReal ENNReal Topology
set_option autoImplicit false

/-- On each finite horizon, the continuous clock has a geometric tail on a positive grid. -/
theorem solution {Omega : Type} [MeasurableSpace Omega]
    (P : Measure Omega) [IsProbabilityMeasure P]
    (F : NNReal → MeasurableSpace Omega)
    (X : NNReal → Omega → ℝ) (L : NNReal → Omega → NNReal)
    (hX : IsRealLevyProcess P X)
    (hL : IsAdmissibleLocalTimeAtMaximum P F X L)
    (hCont : ∀ᵐ w ∂P, Continuous (fun t => L t w) ∧ L 0 w = 0)
    (r : NNReal) :
    ∃ a : NNReal, 0 < a ∧ ∃ ρ : ENNReal, ρ < 1 ∧
      ∀ n : ℕ, P {w | (n:NNReal)*a < L r w} ≤ ρ^n := by
  have hm : Measurable (L r) := (hL.2.2.1 r).mono (hL.1.2 r) le_rfl
  have hlt : ∃ n : ℕ, P {w | (n:NNReal) ≤ L r w} < 1 := by
    by_contra! hn
    have hAE (n : ℕ) : ∀ᵐ w ∂P, (n:NNReal) ≤ L r w := by
      rw [ae_iff]
      have hs : MeasurableSet {w | (n:NNReal) ≤ L r w} :=
        measurableSet_le measurable_const hm
      change P {w | ¬ (n:NNReal) ≤ L r w} = 0
      rw [show {w | ¬ (n:NNReal) ≤ L r w} = {w | (n:NNReal) ≤ L r w}ᶜ from rfl]
      rw [measure_compl hs (measure_ne_top P _),measure_univ]
      exact tsub_eq_zero_of_le (hn n)
    have hAll : ∀ᵐ w ∂P, ∀ n : ℕ, (n:NNReal) ≤ L r w := ae_all_iff.mpr hAE
    obtain ⟨w,hw⟩ := hAll.exists
    obtain ⟨n,hn'⟩ := exists_nat_gt (L r w)
    exact (not_lt_of_ge (hw n)) hn'
  obtain ⟨m,hm'⟩ := hlt
  have hmpos : 0 < (m:NNReal) := by
    by_contra! hn
    have hz : (m:NNReal) = 0 := le_antisymm hn bot_le
    simp [hz,measure_univ] at hm'
  let a : NNReal := m
  let ρ := P {w | inverseLocalTime L a w ≤ (r:WithTop NNReal)}
  have hρ : ρ < 1 := by
    apply lt_of_le_of_lt _ hm'
    apply measure_mono_ae
    filter_upwards [hCont,hL.2.2.2.1] with w hc hl
    intro ht
    change inverseLocalTime L a w ≤ (r:WithTop NNReal) at ht
    obtain ⟨u,hu⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (ht.trans_lt (WithTop.coe_lt_top r)))
    have hlevel := (WorkerC.continuousInverseRestart L w hl.2.1 hc.1 hc.2 a u hu.symm).1
    rw [← hu] at ht
    change a ≤ L r w
    rw [← hlevel]
    exact hl.2.1 (WithTop.coe_le_coe.mp ht)
  have hpow (n : ℕ) : P {w | inverseLocalTime L ((n:NNReal)*a) w ≤ (r:WithTop NNReal)} ≤ ρ^n := by
    induction n with
    | zero =>
      rw [pow_zero]
      exact (measure_mono (subset_univ _)).trans_eq measure_univ
    | succ n ih =>
      push_cast
      rw [add_mul,one_mul,pow_succ]
      exact (continuousInverseFiniteHorizonTailSubmultiplicative P F X L hX hL hCont
        ((n:NNReal)*a) a r).trans (by gcongr)
  refine ⟨a,hmpos,ρ,hρ,?_⟩
  intro n
  apply le_trans _ (hpow n)
  apply measure_mono
  intro w hw
  change (n:NNReal)*a < L r w at hw
  exact sInf_le (show (r:WithTop NNReal) ∈ ((fun u : NNReal => (u:WithTop NNReal)) '' {u | (n:NNReal)*a < L u w}) from ⟨r,hw,rfl⟩)
