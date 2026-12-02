-- Prove2me | solution 1 for GIGnBounds.Tail.lemma_13_shift
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-01T07:01:55.822252+00:00
-- url     : https://prove2.me/submissions/7918ed38-98f2-4222-82a3-ffd107f08a2d

import Mathlib
import Definitions.hex_d9.hex_7d.Def_GIGnBounds_Tail_Setting
import Theorems.hex_27.hex_c1.Thm_GIGnBounds_Tail_lemma_18
import Theorems.hex_c6.hex_32.Thm_GIGnBounds_Tail_pooled_increment_stationary

open MeasureTheory ProbabilityTheory

namespace GIGnBounds.Tail
namespace RLib



lemma measurable_natCard {Ω : Type*} [MeasurableSpace Ω] (p : ℕ → Ω → Prop)
    (hp : ∀ k, MeasurableSet {ω | p k ω}) : Measurable (fun ω => Nat.card {k // p k ω}) := by
  classical
  apply measurable_to_countable'
  intro m
  -- infinite part
  set Inf := {ω | ∀ N : ℕ, ∃ k, N ≤ k ∧ p k ω} with hInf
  have hInfm : MeasurableSet Inf := by
    have : Inf = ⋂ N : ℕ, ⋃ k : ℕ, ⋃ (_ : N ≤ k), {ω | p k ω} := by
      ext ω; simp [hInf]
    rw [this]
    exact MeasurableSet.iInter fun N => MeasurableSet.iUnion fun k =>
      MeasurableSet.iUnion fun _ => hp k
  -- finite part: exists a finset equal to the set
  set Fin' := ⋃ F : Finset ℕ, ⋃ (_ : F.card = m), {ω | ∀ k, p k ω ↔ k ∈ F} with hFin'
  have hFinm : MeasurableSet Fin' := by
    refine MeasurableSet.iUnion fun F => MeasurableSet.iUnion fun _ => ?_
    have : {ω | ∀ k, p k ω ↔ k ∈ F} = ⋂ k : ℕ, (if k ∈ F then {ω | p k ω} else {ω | p k ω}ᶜ) := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_iInter]
      refine forall_congr' fun k => ?_
      split_ifs with h <;> simp [h]
    rw [this]
    exact MeasurableSet.iInter fun k => by split_ifs <;> [exact hp k; exact (hp k).compl]
  have key : (fun ω => Nat.card {k // p k ω}) ⁻¹' {m} =
      Fin' ∪ (if m = 0 then Inf else ∅) := by
    ext ω
    simp only [Set.mem_preimage, Set.mem_singleton_iff, Set.mem_union]
    by_cases hfin : {k | p k ω}.Finite
    · have hnotInf : ω ∉ Inf := by
        intro h
        obtain ⟨N, hN⟩ := hfin.bddAbove
        obtain ⟨k, hk1, hk2⟩ := h (N + 1)
        have := hN hk2; omega
      have hc : Nat.card {k // p k ω} = hfin.toFinset.card := by
        rw [← Set.ncard_eq_toFinset_card _ hfin]; rfl
      rw [hc]
      constructor
      · intro h
        left
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq]
        exact ⟨hfin.toFinset, h, fun k => by simp⟩
      · rintro (h | h)
        · simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq] at h
          obtain ⟨F, hF, hFk⟩ := h
          have : hfin.toFinset = F := by ext k; simp [hFk k]
          rw [this, hF]
        · split_ifs at h with hm
          · exact absurd h hnotInf
          · exact absurd h (Set.notMem_empty _)
    · have hInfω : ω ∈ Inf := by
        intro N
        by_contra hcon
        push Not at hcon
        apply hfin
        exact (Set.finite_lt_nat N).subset (fun k hk => by
          show k < N
          by_contra h; exact hcon k (not_lt.mp h) hk)
      have hc : Nat.card {k // p k ω} = 0 := by
        have : Infinite {k // p k ω} := Set.infinite_coe_iff.mpr hfin
        exact Nat.card_eq_zero_of_infinite
      rw [hc]
      have hnotFin : ω ∉ Fin' := by
        simp only [hFin', Set.mem_iUnion, Set.mem_ofPred_eq, not_exists]
        intro F _ hF
        apply hfin
        exact F.finite_toSet.subset (fun k hk => (hF k).mp hk)
      constructor
      · intro h; right; rw [if_pos h.symm]; exact hInfω
      · rintro (h | h)
        · exact absurd h hnotFin
        · split_ifs at h with hm
          · exact hm.symm
          · exact absurd h (Set.notMem_empty _)
  rw [key]
  exact hFinm.union (by split_ifs <;> [exact hInfm; exact MeasurableSet.empty])

lemma measurable_eqCount {Ω : Type*} [MeasurableSpace Ω] (R : Ω → ℝ) (X : ℕ → Ω → ℝ)
    (hR : Measurable R) (hX : ∀ j, Measurable (X j)) (t : ℝ) :
    Measurable (fun ω => GIGnBounds.Tail.eqCount (R ω) (fun j => X j ω) t) := by
  unfold GIGnBounds.Tail.eqCount
  apply measurable_natCard (fun k ω => R ω + ∑ j ∈ Finset.range k, X j ω ≤ t)
  intro k
  exact measurableSet_le (hR.add (Finset.measurable_sum _ fun j _ => hX j)) measurable_const



/-- `N_{e,i}(0) = 0` almost surely: the first renewal interval is positive and the later ones are
nonnegative almost surely. -/
lemma Ne_zero_ae {n : ℕ} {μS : Measure ℝ} [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) : ∀ᵐ ω ∂P, ∀ i, F.Ne i ω 0 = 0 := by
  have h1 : ∀ i, ∀ᵐ ω ∂P, 0 < F.srv i none ω := by
    intro i
    rw [ae_iff]
    have hm := F.measurable_srv i none
    have : {ω | ¬ 0 < F.srv i none ω} = F.srv i none ⁻¹' Set.Iic 0 := by
      ext ω; simp
    rw [this, ← Measure.map_apply hm measurableSet_Iic, F.law_srv_none i]
    unfold eqLaw
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Set.Iic (0:ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have h2 : ∀ i j, ∀ᵐ ω ∂P, 0 ≤ F.srv i (some j) ω := by
    intro i j
    rw [ae_iff]
    have hm := F.measurable_srv i (some j)
    have : {ω | ¬ 0 ≤ F.srv i (some j) ω} = F.srv i (some j) ⁻¹' Set.Iio 0 := by
      ext ω; simp
    rw [this, ← Measure.map_apply hm measurableSet_Iio, F.law_srv_some i j]
    exact hS.nonneg
  have h1' : ∀ᵐ ω ∂P, ∀ i, 0 < F.srv i none ω := ae_all_iff.mpr h1
  have h2' : ∀ᵐ ω ∂P, ∀ i j, 0 ≤ F.srv i (some j) ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact h2 i
  filter_upwards [h1', h2'] with ω hω1 hω2 i
  unfold ServiceFamily.Ne eqCount
  rw [Nat.card_eq_zero]
  left
  constructor
  rintro ⟨k, hk⟩
  have : 0 ≤ ∑ j ∈ Finset.range k, F.srv i (some j) ω :=
    Finset.sum_nonneg (fun j _ => hω2 i j)
  have := hω1 i
  linarith


lemma measurable_Ne {n : ℕ} {μS : Measure ℝ} {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    (F : ServiceFamily Ω P n μS) (i : Fin n) (t : ℝ) :
    Measurable (fun ω => (F.Ne i ω t : ℝ)) := by
  have := measurable_eqCount (F.srv i none) (fun j => F.srv i (some j))
    (F.measurable_srv i none) (fun j => F.measurable_srv i (some j)) t
  exact (measurable_from_nat (f := fun k : ℕ => (k : ℝ))).comp this

lemma markov_rpow {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
    (Z : Ω → ℝ) (hZ : Measurable Z) (r y B : ℝ) (hr : 0 < r) (hy : 0 < y) (hB0 : 0 ≤ B)
    (hB : ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ r) ∂P ≤ ENNReal.ofReal B) :
    P.real {ω | y ≤ |Z ω|} ≤ B * y ^ (-r) := by
  have hm : AEMeasurable (fun ω => ENNReal.ofReal (|Z ω| ^ r)) P := by
    apply Measurable.aemeasurable
    exact ENNReal.measurable_ofReal.comp ((hZ.abs).pow_const r)
  have h1 := mul_meas_ge_le_lintegral₀ hm (ENNReal.ofReal (y ^ r))
  have hsub : {ω | y ≤ |Z ω|} ⊆ {ω | ENNReal.ofReal (y ^ r) ≤ ENNReal.ofReal (|Z ω| ^ r)} := by
    intro ω hω
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hy.le hω hr.le)
  have h2 : ENNReal.ofReal (y ^ r) * P {ω | y ≤ |Z ω|} ≤ ENNReal.ofReal B :=
    (mul_le_mul_right (measure_mono hsub) _).trans (h1.trans hB)
  have hyr : 0 < y ^ r := by positivity
  rw [measureReal_def]
  have hfin : P {ω | y ≤ |Z ω|} ≠ ⊤ := measure_ne_top _ _
  have h3 : ENNReal.ofReal (y ^ r) * P {ω | y ≤ |Z ω|} = ENNReal.ofReal (y ^ r * (P {ω | y ≤ |Z ω|}).toReal) := by
    rw [ENNReal.ofReal_mul hyr.le, ENNReal.ofReal_toReal hfin]
  rw [h3, ENNReal.ofReal_le_ofReal_iff hB0] at h2
  rw [Real.rpow_neg hy.le, ← div_eq_mul_inv, le_div_iff₀ hyr]
  linarith

lemma telescope (f : ℕ → ℝ) (i j : ℕ) (hi : 1 ≤ i) (hij : i ≤ j + 1) :
    ∑ l ∈ Finset.Icc i j, (f l - f (l - 1)) = f j - f (i - 1) := by
  induction j with
  | zero =>
    have : i = 1 := by omega
    subst this; simp
  | succ j ih =>
    rcases Nat.lt_or_ge (j + 1) i with h | h
    · have : i = j + 2 := by omega
      subst this
      rw [Finset.Icc_eq_empty (by omega)]; simp
    · rw [Finset.sum_Icc_succ_top h, ih (by omega)]
      simp

lemma diverge (a : ℕ → ℝ) (ha : ∀ k, 0 ≤ a k) (ε : ℝ) (hε : 0 < ε)
    (hinf : ∀ N, ∃ j ≥ N, ε ≤ a j) (T t : ℝ) :
    {k : ℕ | T + ∑ j ∈ Finset.range k, a j ≤ t}.Finite := by
  have mono : ∀ k k', k ≤ k' → ∑ j ∈ Finset.range k, a j ≤ ∑ j ∈ Finset.range k', a j :=
    fun k k' h => Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr h)
      (fun i _ _ => ha i)
  have key : ∀ M : ℕ, ∃ K, ∀ k ≥ K, (M : ℝ) * ε ≤ ∑ j ∈ Finset.range k, a j := by
    intro M
    induction M with
    | zero => exact ⟨0, fun k _ => by simpa using Finset.sum_nonneg (fun i _ => ha i)⟩
    | succ M ih =>
      obtain ⟨K, hK⟩ := ih
      obtain ⟨j, hj, hεj⟩ := hinf K
      refine ⟨j + 1, fun k hk => ?_⟩
      have h1 := hK j hj
      have h2 := mono (j + 1) k hk
      rw [Finset.sum_range_succ] at h2
      push_cast; linarith
  obtain ⟨M, hM⟩ := exists_nat_gt ((t - T) / ε)
  obtain ⟨K, hK⟩ := key M
  apply (Finset.finite_toSet (Finset.range K)).subset
  intro k hk
  simp only [Set.mem_ofPred_eq] at hk
  simp only [Finset.coe_range, Set.mem_Iio]
  by_contra hcon
  have := hK k (not_lt.mp hcon)
  rw [div_lt_iff₀ hε] at hM
  linarith

lemma exists_eps (μ : Measure ℝ) [IsProbabilityMeasure μ] (h : IsTimeLaw μ) :
    ∃ ε > 0, 0 < μ (Set.Ici ε) := by
  by_contra hc
  push Not at hc
  have hnull : μ {x : ℝ | ¬ x ≤ 0} = 0 := by
    apply measure_mono_null (t := ⋃ n : ℕ, Set.Ici (1 / ((n : ℝ) + 1)))
    · intro x hx
      simp only [Set.mem_ofPred_eq, not_le] at hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact Set.mem_iUnion.mpr ⟨n, le_of_lt hn⟩
    · exact measure_iUnion_null (fun n => le_antisymm (hc _ (by positivity)) bot_le)
  have hae : (fun x : ℝ => x) ≤ᵐ[μ] 0 := by
    rw [Filter.EventuallyLE, ae_iff]; simpa using hnull
  have := integral_nonpos_of_ae hae
  linarith [h.mean_pos]


/-- Almost surely, for every server the first interval is positive, the later intervals are
nonnegative, and only finitely many renewals occur in every bounded interval. -/
lemma good_ae {n : ℕ} {μS : Measure ℝ} [IsProbabilityMeasure μS] (hS : IsTimeLaw μS)
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) :
    ∀ᵐ ω ∂P, ∀ i, 0 < F.srv i none ω ∧ (∀ j, 0 ≤ F.srv i (some j) ω) ∧
      ∀ t : ℝ, {k : ℕ | F.srv i none ω + ∑ j ∈ Finset.range k, F.srv i (some j) ω ≤ t}.Finite := by
  have h1 : ∀ i, ∀ᵐ ω ∂P, 0 < F.srv i none ω := by
    intro i
    rw [ae_iff]
    have hm := F.measurable_srv i none
    have : {ω | ¬ 0 < F.srv i none ω} = F.srv i none ⁻¹' Set.Iic 0 := by
      ext ω; simp
    rw [this, ← Measure.map_apply hm measurableSet_Iic, F.law_srv_none i]
    unfold eqLaw
    rw [withDensity_apply _ measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic]
    have : Set.Iic (0:ℝ) ∩ Set.Ioi 0 = ∅ := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_Iic, Set.mem_Ioi, Set.mem_empty_iff_false,
        iff_false, not_and, not_lt]; intro h; exact h
    rw [this, Measure.restrict_empty, lintegral_zero_measure]
  have h2 : ∀ i j, ∀ᵐ ω ∂P, 0 ≤ F.srv i (some j) ω := by
    intro i j
    rw [ae_iff]
    have hm := F.measurable_srv i (some j)
    have : {ω | ¬ 0 ≤ F.srv i (some j) ω} = F.srv i (some j) ⁻¹' Set.Iio 0 := by
      ext ω; simp
    rw [this, ← Measure.map_apply hm measurableSet_Iio, F.law_srv_some i j]
    exact hS.nonneg
  obtain ⟨ε, hε, hp⟩ := exists_eps μS hS
  have hq : μS (Set.Iio ε) < 1 := by
    rw [← Set.compl_Ici, prob_compl_eq_one_sub measurableSet_Ici]
    exact ENNReal.sub_lt_self ENNReal.one_ne_top one_ne_zero hp.ne'
  have h3 : ∀ i, ∀ᵐ ω ∂P, ∀ N, ∃ j ≥ N, ε ≤ F.srv i (some j) ω := by
    intro i
    have hind : iIndepFun (fun j : ℕ => F.srv i (some j)) P := by
      have := F.indep_srv.precomp (g := fun j : ℕ => (i, (some j : Option ℕ)))
        (by intro a b h; simpa using h)
      exact this
    rw [ae_all_iff]; intro N
    rw [ae_iff]
    apply le_antisymm _ bot_le
    apply ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hq)
    intro M
    have hsub : {ω | ¬ ∃ j ≥ N, ε ≤ F.srv i (some j) ω} ⊆
        ⋂ j ∈ Finset.Ico N (N + M), F.srv i (some j) ⁻¹' Set.Iio ε := by
      intro ω hω
      simp only [Set.mem_ofPred_eq, not_exists, not_and, not_le] at hω
      simp only [Set.mem_iInter, Set.mem_preimage, Set.mem_Iio, Finset.mem_Ico]
      intro j hj; exact hω j hj.1
    refine (measure_mono hsub).trans (le_of_eq ?_)
    rw [hind.meas_biInter (fun j _ => ⟨Set.Iio ε, measurableSet_Iio, rfl⟩)]
    have : ∀ j, P (F.srv i (some j) ⁻¹' Set.Iio ε) = μS (Set.Iio ε) := by
      intro j
      rw [← Measure.map_apply (F.measurable_srv i (some j)) measurableSet_Iio, F.law_srv_some i j]
    simp only [this, Finset.prod_const, Nat.card_Ico, Nat.add_sub_cancel_left]
  have h1' : ∀ᵐ ω ∂P, ∀ i, 0 < F.srv i none ω := ae_all_iff.mpr h1
  have h2' : ∀ᵐ ω ∂P, ∀ i j, 0 ≤ F.srv i (some j) ω := by
    rw [ae_all_iff]; intro i; rw [ae_all_iff]; exact h2 i
  have h3' : ∀ᵐ ω ∂P, ∀ i, ∀ N, ∃ j ≥ N, ε ≤ F.srv i (some j) ω := ae_all_iff.mpr h3
  filter_upwards [h1', h2', h3'] with ω hω1 hω2 hω3 i
  exact ⟨hω1 i, hω2 i, fun t => diverge _ (hω2 i) ε hε (hω3 i) _ t⟩

lemma eqCount_mono (R : ℝ) (X : ℕ → ℝ) (hX : ∀ j, 0 ≤ X j)
    (hfin : ∀ t : ℝ, {k : ℕ | R + ∑ j ∈ Finset.range k, X j ≤ t}.Finite) {t t' : ℝ} (h : t ≤ t') :
    eqCount R X t ≤ eqCount R X t' := by
  unfold eqCount
  apply Nat.card_mono (hfin t')
  intro k hk; exact le_trans hk h

end RLib
end GIGnBounds.Tail

open GIGnBounds.Tail GIGnBounds.Tail.RLib

theorem solution (n : ℕ) (hn : 1 ≤ n) (μS : Measure ℝ) [IsProbabilityMeasure μS]
    (hS : IsTimeLaw μS) (hS1 : mean μS = 1)
    (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (F : ServiceFamily Ω P n μS) (C₂ r₂ : ℝ) (hC₂ : 0 < C₂) (hr₂ : 2 < r₂)
    (hii : ∀ t : ℝ, 2 / (n : ℝ) ≤ t → t ≤ 1 →
      ∫⁻ ω, ENNReal.ofReal (|∑ i, (F.Ne i ω t : ℝ) - n * t| ^ r₂) ∂P ≤
        ENNReal.ofReal (C₂ * ((n : ℝ) * t) ^ (r₂ / 2)))
    (a : ℝ) (ha : 0 ≤ a) (t₀ : ℝ) (ht₀ : 0 ≤ t₀) (ht₀' : t₀ ≤ 1) (x : ℝ) (hx : 4 ≤ x) :
    P.real {ω | (x : EReal) ≤ supUpTo (fun t => (n : ℝ) * t -
        (∑ i, (F.Ne i ω (a + t) : ℝ) - ∑ i, (F.Ne i ω a : ℝ))) t₀} ≤
      8 / 10 * (57 / 10 * (r₂ + 1) / (r₂ / 2 - 1)) ^ (r₂ + 1) * C₂ * ((n : ℝ) * t₀) ^ (r₂ / 2) *
        x ^ (-r₂) := by
  have hn0 : (0:ℝ) < n := by exact_mod_cast hn
  set γ : ℝ := r₂ / 2 with hγ
  have hγ1 : 1 < γ := by rw [hγ]; linarith
  have hγν : γ ≤ r₂ := by rw [hγ]; linarith
  set C : ℝ := 2 * C₂ ^ γ⁻¹ with hC
  have hC0 : 0 < C := by positivity
  have hCγ : C ^ γ = 2 ^ γ * C₂ := by
    rw [hC, Real.mul_rpow (by norm_num) (by positivity), Real.rpow_inv_rpow hC₂.le (by linarith)]
  set L : ℕ := ⌊(n : ℝ) * t₀ / 2⌋₊ with hL
  have hLle : (L : ℝ) ≤ n * t₀ / 2 := Nat.floor_le (by positivity)
  set M : ℕ → Ω → ℝ := fun l ω => ∑ i, (F.Ne i ω (a + 2 * l / n) : ℝ) with hM
  set X : ℕ → Ω → ℝ := fun l ω => 2 - (M l ω - M (l - 1) ω) with hX
  have hblock : ∀ ω (i j : ℕ), 1 ≤ i → i ≤ j →
      ∑ l ∈ Finset.Icc i j, X l ω = 2 * ((j : ℝ) - i + 1) - (M j ω - M (i - 1) ω) := by
    intro ω i j hi hij
    have h1 : ∑ l ∈ Finset.Icc i j, X l ω =
        ∑ l ∈ Finset.Icc i j, (2:ℝ) - ∑ l ∈ Finset.Icc i j, (M l ω - M (l - 1) ω) := by
      rw [← Finset.sum_sub_distrib]
    rw [h1, telescope (fun l => M l ω) i j hi (by omega), Finset.sum_const, Nat.card_Icc,
      nsmul_eq_mul]
    rw [Nat.cast_sub (by omega)]; push_cast; ring
  have hcond : ∀ y : ℝ, 0 < y → ∀ i j : ℕ, 1 ≤ i → i ≤ j → j ≤ L →
      P.real {ω | y ≤ |∑ l ∈ Finset.Icc i j, X l ω|} ≤
        (C * ((j : ℝ) - i + 1)) ^ γ * y ^ (-r₂) := by
    intro y hy i j hi1 hij hjL
    have hm1 : (1:ℝ) ≤ (j : ℝ) - i + 1 := by
      have : (i : ℝ) ≤ j := by exact_mod_cast hij
      linarith
    set m : ℝ := (j : ℝ) - i + 1 with hm
    set τ : ℝ := 2 * m / n with hτ
    have hτ2 : 2 / (n:ℝ) ≤ τ := by rw [hτ]; gcongr; linarith
    have hτ1 : τ ≤ 1 := by
      have h2 : (j:ℝ) ≤ L := by exact_mod_cast hjL
      have hi' : (1:ℝ) ≤ i := by exact_mod_cast hi1
      rw [hτ, div_le_one hn0]
      nlinarith
    set a' : ℝ := a + 2 * ((i - 1 : ℕ) : ℝ) / n with ha'
    have ha'0 : 0 ≤ a' := by positivity
    have ha'τ : a' + τ = a + 2 * (j:ℝ) / n := by
      rw [ha', hτ, hm, Nat.cast_sub hi1]; field_simp; push_cast; ring
    have hnτ : (n:ℝ) * τ = 2 * m := by rw [hτ]; field_simp
    set Z : Ω → ℝ := fun ω => ∑ i', ((F.Ne i' ω (a' + τ) : ℝ) - (F.Ne i' ω a' : ℝ)) - n * τ
      with hZ
    have hZeq : ∀ ω, |∑ l ∈ Finset.Icc i j, X l ω| = |Z ω| := by
      intro ω
      rw [hblock ω i j hi1 hij, hZ]
      simp only [Finset.sum_sub_distrib, hM]
      rw [ha'τ, hnτ, abs_sub_comm]
    simp only [hZeq]
    have hZm : Measurable Z := by
      simp only [hZ]
      exact (Finset.measurable_sum _ fun i' _ =>
        (measurable_Ne F i' _).sub (measurable_Ne F i' _)).sub measurable_const
    have hmom : ∫⁻ ω, ENNReal.ofReal (|Z ω| ^ r₂) ∂P ≤
        ENNReal.ofReal (C₂ * ((n:ℝ) * τ) ^ γ) := by
      have hg : Measurable (fun u : ℝ => ENNReal.ofReal (|u - n * τ| ^ r₂)) :=
        ENNReal.measurable_ofReal.comp ((measurable_id.sub measurable_const).abs.pow_const r₂)
      have := pooled_increment_stationary n μS hS Ω P F a' τ ha'0 (le_trans (by positivity) hτ2) _ hg
      simp only [hZ]
      rw [this]
      exact hii τ hτ2 hτ1
    refine (markov_rpow P Z hZm r₂ y _ (by linarith) hy (by positivity) hmom).trans
      (le_of_eq ?_)
    rw [hnτ, Real.mul_rpow hC0.le (by linarith), hCγ, Real.mul_rpow (by norm_num) (by linarith)]
    ring
  have hx2 : 0 < x - 2 := by linarith
  have hL18 := lemma_18 P L X γ r₂ C hγ1 hγν hC0 hcond (x - 2) hx2
  -- the good set
  set G : Set Ω := {ω | ∀ i, 0 < F.srv i none ω ∧ (∀ j, 0 ≤ F.srv i (some j) ω) ∧
      ∀ t : ℝ, {k : ℕ | F.srv i none ω + ∑ j ∈ Finset.range k, F.srv i (some j) ω ≤ t}.Finite}
    with hG
  have hGnull : P Gᶜ = 0 := by
    have := good_ae hS F
    rw [ae_iff] at this; exact this
  have hsub : {ω | (x : EReal) ≤ supUpTo (fun t => (n : ℝ) * t -
        (∑ i, (F.Ne i ω (a + t) : ℝ) - ∑ i, (F.Ne i ω a : ℝ))) t₀} ⊆
      {ω | ∃ i ∈ Finset.Icc 1 L, x - 2 ≤ |∑ l ∈ Finset.Icc 1 i, X l ω|} ∪ Gᶜ := by
    intro ω hω
    by_cases hg : ω ∈ G
    · left
      have hmono : ∀ i (t t' : ℝ), t ≤ t' → (F.Ne i ω t : ℝ) ≤ F.Ne i ω t' := by
        intro i t t' htt'
        obtain ⟨_, h2, h3⟩ := hg i
        exact_mod_cast eqCount_mono _ _ h2 h3 htt'
      set S : ℕ → ℝ := fun k => 2 * (k:ℝ) - (M k ω - M 0 ω) with hSdef
      obtain ⟨k₀, hk₀, hk₀max⟩ := Finset.exists_max_image (Finset.range (L + 1)) S
        ⟨0, by simp⟩
      have hM0 : M 0 ω = ∑ i, (F.Ne i ω a : ℝ) := by simp [hM]
      have hbound : supUpTo (fun t => (n : ℝ) * t -
          (∑ i, (F.Ne i ω (a + t) : ℝ) - ∑ i, (F.Ne i ω a : ℝ))) t₀ ≤ ((2 + S k₀ : ℝ) : EReal) := by
        unfold supUpTo
        refine iSup₂_le fun u hu => ?_
        rw [EReal.coe_le_coe_iff]
        set k : ℕ := ⌊(n:ℝ) * u / 2⌋₊ with hk
        have hkL : k ≤ L := Nat.floor_mono (by nlinarith [hu.2])
        have hku : (k:ℝ) ≤ n * u / 2 := Nat.floor_le (by nlinarith [hu.1])
        have hku2 : (n:ℝ) * u / 2 < k + 1 := Nat.lt_floor_add_one _
        have hMk : M k ω ≤ ∑ i, (F.Ne i ω (a + u) : ℝ) := by
          simp only [hM]
          refine Finset.sum_le_sum fun i _ => hmono i _ _ ?_
          have : 2 * (k:ℝ) / n ≤ u := by rw [div_le_iff₀ hn0]; linarith
          linarith
        have hSk : S k ≤ S k₀ := hk₀max k (by simp; omega)
        simp only [hSdef] at hSk
        rw [← hM0]
        linarith
      have hxS : x ≤ 2 + S k₀ := by
        have := hω.trans hbound
        exact_mod_cast this
      have hk₀0 : k₀ ≠ 0 := by
        intro h
        rw [h] at hxS
        simp [hSdef] at hxS
        linarith
      refine ⟨k₀, ?_, ?_⟩
      · simp at hk₀; simp; omega
      · rw [hblock ω 1 k₀ le_rfl (by omega)]
        refine le_trans ?_ (le_abs_self _)
        simp only [hSdef] at hxS
        push_cast
        linarith
    · right; exact hg
  calc P.real {ω | (x : EReal) ≤ supUpTo (fun t => (n : ℝ) * t -
        (∑ i, (F.Ne i ω (a + t) : ℝ) - ∑ i, (F.Ne i ω a : ℝ))) t₀}
      ≤ P.real {ω | ∃ i ∈ Finset.Icc 1 L, x - 2 ≤ |∑ l ∈ Finset.Icc 1 i, X l ω|} + P.real Gᶜ :=
        (measureReal_mono hsub (measure_ne_top _ _)).trans (measureReal_union_le _ _)
    _ = P.real {ω | ∃ i ∈ Finset.Icc 1 L, x - 2 ≤ |∑ l ∈ Finset.Icc 1 i, X l ω|} := by
        rw [measureReal_def _ Gᶜ, hGnull]; simp
    _ ≤ _ := hL18
    _ ≤ _ := by
        set Q : ℝ := (r₂ + 1) / (γ - 1) with hQ
        have hQ0 : 0 < Q := by rw [hQ]; apply div_pos <;> linarith
        have e1 : 2 * (r₂ + 1) / (γ - 1) = 2 * Q := by rw [hQ, mul_div_assoc]
        have e2 : 57 / 10 * (r₂ + 1) / (γ - 1) = 57 / 10 * Q := by rw [hQ, mul_div_assoc]
        rw [e1, e2, Real.mul_rpow (by norm_num) hQ0.le, Real.mul_rpow (by norm_num) hQ0.le]
        -- (C L)^γ ≤ C₂ (n t₀)^γ
        have hB : (C * L) ^ γ ≤ C₂ * ((n:ℝ) * t₀) ^ γ := by
          rw [Real.mul_rpow hC0.le (Nat.cast_nonneg _), hCγ]
          have h1 : (L:ℝ) ^ γ ≤ ((n:ℝ) * t₀ / 2) ^ γ :=
            Real.rpow_le_rpow (Nat.cast_nonneg _) hLle (by linarith)
          rw [Real.div_rpow (by positivity) (by norm_num)] at h1
          have h2 : (2:ℝ) ^ γ * (L:ℝ) ^ γ ≤ ((n:ℝ) * t₀) ^ γ := by
            rw [le_div_iff₀ (by positivity)] at h1; linarith
          nlinarith
        have hE : (x - 2) ^ (-r₂) ≤ 2 ^ r₂ * x ^ (-r₂) := by
          have h1 : (x - 2) ^ (-r₂) ≤ (x / 2) ^ (-r₂) :=
            Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
          rw [Real.div_rpow (by linarith) (by norm_num), Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2),
            div_inv_eq_mul] at h1
          linarith
        have hK : 9 / 4 * 2 ^ γ * (2:ℝ) ^ (r₂ + 1) * 2 ^ r₂ ≤ 8 / 10 * (57 / 10 : ℝ) ^ (r₂ + 1) := by
          have hc : (2:ℝ) ^ ((5:ℝ)/2) ≤ 57 / 10 := by
            have h32 : ((2:ℝ) ^ ((5:ℝ)/2)) ^ (2:ℕ) = 32 := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
            nlinarith [Real.rpow_nonneg (by norm_num : (0:ℝ) ≤ 2) ((5:ℝ)/2)]
          have hpow : ((2:ℝ) ^ ((5:ℝ)/2)) ^ r₂ ≤ (57 / 10 : ℝ) ^ r₂ :=
            Real.rpow_le_rpow (by positivity) hc (by linarith)
          have eL : 9 / 4 * 2 ^ γ * (2:ℝ) ^ (r₂ + 1) * 2 ^ r₂ = 9 / 2 * ((2:ℝ) ^ ((5:ℝ)/2)) ^ r₂ := by
            rw [← Real.rpow_mul (by norm_num), Real.rpow_add (by norm_num), Real.rpow_one, hγ]
            rw [show (2:ℝ) ^ r₂ = (2:ℝ) ^ (r₂ / 2) * (2:ℝ) ^ (r₂ / 2) by
              rw [← Real.rpow_add (by norm_num)]; ring_nf]
            rw [show (5:ℝ) / 2 * r₂ = r₂ / 2 + r₂ / 2 + r₂ / 2 + r₂ / 2 + r₂ / 2 by ring,
              Real.rpow_add (by norm_num), Real.rpow_add (by norm_num), Real.rpow_add (by norm_num),
              Real.rpow_add (by norm_num)]
            ring
          have eR : 8 / 10 * (57 / 10 : ℝ) ^ (r₂ + 1) = 456 / 100 * (57 / 10 : ℝ) ^ r₂ := by
            rw [Real.rpow_add (by norm_num), Real.rpow_one]; ring
          rw [eL, eR]
          nlinarith [Real.rpow_nonneg (by positivity : (0:ℝ) ≤ 2 ^ ((5:ℝ)/2)) r₂]
        have hQp : 0 ≤ Q ^ (r₂ + 1) := by positivity
        have hBp : 0 ≤ (C * L) ^ γ := by positivity
        have hEp : 0 ≤ (x - 2) ^ (-r₂) := by positivity
        have hXp : 0 ≤ x ^ (-r₂) := by positivity
        have hNp : 0 ≤ C₂ * ((n:ℝ) * t₀) ^ γ := by positivity
        calc 9 / 4 * 2 ^ γ * ((2:ℝ) ^ (r₂ + 1) * Q ^ (r₂ + 1)) * (C * L) ^ γ * (x - 2) ^ (-r₂)
            ≤ 9 / 4 * 2 ^ γ * ((2:ℝ) ^ (r₂ + 1) * Q ^ (r₂ + 1)) * (C₂ * ((n:ℝ) * t₀) ^ γ) *
                (2 ^ r₂ * x ^ (-r₂)) := by
              apply mul_le_mul (mul_le_mul_of_nonneg_left hB (by positivity)) hE hEp
                (by positivity)
          _ = (9 / 4 * 2 ^ γ * (2:ℝ) ^ (r₂ + 1) * 2 ^ r₂) *
                (Q ^ (r₂ + 1) * (C₂ * ((n:ℝ) * t₀) ^ γ) * x ^ (-r₂)) := by ring
          _ ≤ (8 / 10 * (57 / 10 : ℝ) ^ (r₂ + 1)) *
                (Q ^ (r₂ + 1) * (C₂ * ((n:ℝ) * t₀) ^ γ) * x ^ (-r₂)) :=
              mul_le_mul_of_nonneg_right hK (by positivity)
          _ = _ := by ring
