-- Prove2me | solution 1 for Noba2018.Periodic.lemma5_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-08T17:48:31.951705+00:00
-- url     : https://prove2.me/submissions/695fbf34-4671-43e7-95fa-5d323124f5b7
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Definitions.hex_01.hex_96.Def_Noba2018_Periodic_Model
import Theorems.hex_79.hex_3f.Thm_Noba2018_Periodic_policy_measurability
import Theorems.hex_e6.hex_5b.Thm_Noba2018_Periodic_verification_finite_horizon

open MeasureTheory ProbabilityTheory Filter Set AvramDividend.Classical Noba2018.Periodic
open scoped NNReal ENNReal Topology BigOperators _root_.Classical
noncomputable section
set_option autoImplicit false

private theorem policy_value_le_of_finite_cash_bounds {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {P : Measure Ω} {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕)
    (q x : ℝ) (T : ℕ → Ω → ℝ≥0) (a : ℕ → Ω → ℝ) (C : ℝ≥0∞)
    (hT : ∀ n, Measurable (T n)) (ha : ∀ n, Measurable (a n))
    (hR : Measurable (ruin L x T a))
    (hbound : ∀ t : ℝ≥0,
      (∫⁻ ω, (∑' n, if T n ω ≤ t ∧ (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0) ∂P) ≤ C) :
    policyValue L q x T a ≤ C := by
  let G := fun n ω =>
    if (T n ω : ℝ≥0∞) ≤ ruin L x T a ω then
        ENNReal.ofReal (Real.exp (-q*(T n ω : ℝ))*a n ω) else 0
  let H := fun (k n : ℕ) ω => if T n ω ≤ (k : ℝ≥0) then G n ω else 0
  have hmG (n : ℕ) : Measurable (G n) := by
    refine Measurable.ite (measurableSet_le ?_ hR) ?_ measurable_const
    · exact measurable_coe_nnreal_ennreal.comp (hT n)
    · exact ((Real.measurable_exp.comp
        (measurable_const.mul (measurable_subtype_coe.comp (hT n)))).mul (ha n)).ennreal_ofReal
  have hmH (k n : ℕ) : Measurable (H k n) :=
    Measurable.ite (measurableSet_le (hT n) measurable_const) (hmG n) measurable_const
  have hmono (n : ℕ) : Monotone (fun k => H k n) := by
    intro i j hij ω
    dsimp [H]
    by_cases h : T n ω ≤ (i : ℝ≥0)
    · rw [if_pos h, if_pos (h.trans (Nat.cast_le.mpr hij))]
    · rw [if_neg h]
      exact zero_le
  have hm (k : ℕ) : Measurable (fun ω => ∑' n, H k n ω) :=
    Measurable.tsum (fun n => hmH k n)
  have he (ω : Ω) : (∑' n, G n ω) = ⨆ k : ℕ, ∑' n, H k n ω := by
    refine le_antisymm ?_ (iSup_le fun k => ENNReal.tsum_le_tsum fun n => ?_)
    · rw [ENNReal.tsum_eq_iSup_sum]
      refine iSup_le fun s => ?_
      have he (s : Finset ℕ) : ∃ k : ℕ, ∀ n ∈ s, T n ω ≤ (k : ℝ≥0) := by
        induction s using Finset.induction_on with
        | empty => exact ⟨0, by simp⟩
        | @insert i s hi ih =>
          obtain ⟨ki,hki⟩ := exists_nat_ge (T i ω)
          obtain ⟨ks,hks⟩ := ih
          refine ⟨max ki ks,fun n hn => ?_⟩
          rcases Finset.mem_insert.1 hn with rfl | hn
          · exact hki.trans (Nat.cast_le.mpr (le_max_left _ _))
          · exact (hks n hn).trans (Nat.cast_le.mpr (le_max_right _ _))
      obtain ⟨k,hk⟩ := he s
      refine le_iSup_of_le k ?_
      have heq : (∑ n ∈ s, G n ω) = ∑ n ∈ s, H k n ω :=
        Finset.sum_congr rfl fun n hn => by simp [H, hk n hn]
      rw [heq]
      exact ENNReal.sum_le_tsum s
    · dsimp [H]
      split
      · exact le_rfl
      · exact zero_le
  calc
    policyValue L q x T a = ∫⁻ ω, ∑' n, G n ω ∂P := rfl
    _ = ∫⁻ ω, ⨆ k : ℕ, ∑' n, H k n ω ∂P := lintegral_congr he
    _ = ⨆ k : ℕ, ∫⁻ ω, ∑' n, H k n ω ∂P :=
      lintegral_iSup hm (fun i j hij ω => ENNReal.tsum_le_tsum fun n => hmono n hij ω)
    _ ≤ C := by
      refine iSup_le fun k => ?_
      simpa only [H,G, ite_and] using hbound (k : ℝ≥0)

theorem solution {Ω : Type*} [mΩ : MeasurableSpace Ω] {P : Measure Ω}
    {𝓕 : Filtration ℝ≥0 mΩ} (L : SpectrallyNegativeLevy P 𝓕) (hL : RiskModel L)
    (q r : ℝ) (hq : 0 < q) (T : ℕ → Ω → ℝ≥0) (hT : IsObservationClock L r T)
    (f : ℝ → ℝ) (a : ℝ → ℕ → Ω → ℝ)
    (hzero : ∀ x < 0, f x = 0)
    (hnonneg : ∀ x, 0 ≤ f x) (hcont : ContinuousOn f (Ici 0))
    (hsmooth : KLP2012.SufficientlySmooth L f)
    (hatt : ∀ x ≥ 0, IsPolicy L x T (a x) ∧
      policyValue L q x T (a x) = ENNReal.ofReal (f x))
    (hgen : ∀ x > 0, L.GeneratorIntegrable f x ∧
      discountedGenerator L q f x+r*intervention f x ≤ 0) :
    ∀ x ≥ 0, policyValue L q x T (a x) = optimalValue L q x T := by
  intro x hx
  have ha := hatt x hx
  refine le_antisymm ?_ ?_
  · unfold optimalValue
    exact le_iSup_of_le (a x) (le_iSup (fun _ : IsPolicy L x T (a x) =>
      policyValue L q x T (a x)) ha.1)
  · rw [ha.2]
    unfold optimalValue
    refine iSup_le fun a' => iSup_le fun ha' => ?_
    have hR := (policy_measurability L hL r T hT x a' ha').2.2.2.1
    refine policy_value_le_of_finite_cash_bounds L q x T a' _ hT.2.1 ha'.1 hR ?_
    intro t
    have H := verification_finite_horizon L hL q r hq T hT f a hzero hnonneg hcont
      hsmooth hatt hgen x hx a' ha' t
    exact (lintegral_mono (fun _ => le_add_of_nonneg_right bot_le)).trans H
