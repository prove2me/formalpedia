-- Prove2me | solution 1 for RecoveryStorage3SUM.Sampler.uniformVec_prob
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T08:21:51.440055+00:00
-- url     : https://prove2.me/submissions/74f9c9f1-69f3-4457-9b00-46496f4439db

import Mathlib
import Definitions.hex_a8.hex_e2.Def_RecoveryStorage3SUM_Sampler
import Theorems.hex_f8.hex_bf.Thm_RecoveryStorage3SUM_Sampler_coinLaw_run

set_option autoImplicit false

namespace RS3_ACU
open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Sampler MeasureTheory

lemma draw_lt (u : unitInterval) {m : ℕ} (hm : 0 < m) : draw u m < m := by
  unfold draw
  exact lt_of_le_of_lt (min_le_right _ _) (by omega)

lemma draw_measurable (m : ℕ) : Measurable (fun u : unitInterval => draw u m) := by
  have h1 : Measurable (fun u : unitInterval => ⌊(u : ℝ) * m⌋₊) :=
    Nat.measurable_floor.comp (measurable_subtype_coe.mul_const _)
  have h2 : Measurable (fun n : ℕ => min n (m - 1)) := measurable_of_countable _
  exact h2.comp h1

lemma level_measurable (m k : ℕ) : MeasurableSet {u : unitInterval | draw u m = k} :=
  draw_measurable m (measurableSet_singleton k)

lemma level_volume {m k : ℕ} (hm : 0 < m) (hk : k < m) :
    volume {u : unitInterval | draw u m = k} = ENNReal.ofReal ((m : ℝ)⁻¹) := by
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hkR : (k : ℝ) + 1 ≤ m := by exact_mod_cast hk
  have ha0 : (0 : ℝ) ≤ k / m := by positivity
  have ha1 : (k : ℝ) / m ≤ 1 := by rw [div_le_one hmR]; linarith
  have hb0 : (0 : ℝ) ≤ (k + 1) / m := by positivity
  have hb1 : ((k : ℝ) + 1) / m ≤ 1 := by rw [div_le_one hmR]; linarith
  set a : unitInterval := ⟨k / m, ha0, ha1⟩
  set b : unitInterval := ⟨(k + 1) / m, hb0, hb1⟩
  have hlen : ((b : ℝ) - a) = (m : ℝ)⁻¹ := by
    simp only [a, b]; field_simp; ring
  have hsub1 : Set.Ico a b ⊆ {u : unitInterval | draw u m = k} := by
    intro u hu
    obtain ⟨h1, h2⟩ := hu
    have h1' : (k : ℝ) / m ≤ u := h1
    have h2' : (u : ℝ) < (k + 1) / m := h2
    rw [div_le_iff₀ hmR] at h1'
    rw [lt_div_iff₀ hmR] at h2'
    have hf : ⌊(u : ℝ) * m⌋₊ = k := by
      rw [Nat.floor_eq_iff (mul_nonneg u.2.1 hmR.le)]
      exact ⟨h1', h2'⟩
    show min _ _ = k
    rw [hf]; omega
  have hsub2 : {u : unitInterval | draw u m = k} ⊆ Set.Icc a b := by
    intro u hu
    have hu' : min ⌊(u : ℝ) * m⌋₊ (m - 1) = k := hu
    have hu1 : (u : ℝ) ≤ 1 := u.2.2
    have hu0 : (0 : ℝ) ≤ u := u.2.1
    have hx0 : (0 : ℝ) ≤ (u : ℝ) * m := by positivity
    rcases le_total ⌊(u : ℝ) * m⌋₊ (m - 1) with hle | hle
    · rw [min_eq_left hle] at hu'
      have hfl := Nat.floor_le hx0
      have hlt := Nat.lt_floor_add_one ((u : ℝ) * m)
      rw [hu'] at hfl hlt
      refine ⟨?_, ?_⟩
      · show (k : ℝ) / m ≤ u
        rw [div_le_iff₀ hmR]; exact hfl
      · show (u : ℝ) ≤ (k + 1) / m
        rw [le_div_iff₀ hmR]; exact hlt.le
    · rw [min_eq_right hle] at hu'
      have hfl := Nat.floor_le hx0
      have hcast : ((m - 1 : ℕ) : ℝ) ≤ ⌊(u : ℝ) * m⌋₊ := by exact_mod_cast hle
      have hkm : (k : ℝ) = (m : ℝ) - 1 := by
        rw [← hu']; push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
      refine ⟨?_, ?_⟩
      · show (k : ℝ) / m ≤ u
        rw [div_le_iff₀ hmR, hkm]
        have : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
          push_cast [Nat.cast_sub (by omega : 1 ≤ m)]; ring
        linarith
      · show (u : ℝ) ≤ (k + 1) / m
        rw [le_div_iff₀ hmR, hkm]; nlinarith
  apply le_antisymm
  · calc volume {u : unitInterval | draw u m = k} ≤ volume (Set.Icc a b) := measure_mono hsub2
      _ = ENNReal.ofReal ((m : ℝ)⁻¹) := by rw [unitInterval.volume_Icc, hlen]
  · calc ENNReal.ofReal ((m : ℝ)⁻¹) = volume (Set.Ico a b) := by
          rw [unitInterval.volume_Ico, hlen]
      _ ≤ _ := measure_mono hsub1

/-- The cylinder of coin sequences whose first `K` draws are `v`. -/
def cyl (K : ℕ) (M : Fin K → ℕ) (v : Fin K → ℕ) : Set Coins :=
  {ω : Coins | ∀ i : Fin K, draw (ω i) (M i) = v i}

/-- The coordinate sets of the cylinder, indexed by `ℕ`. -/
def tset (K : ℕ) (M : Fin K → ℕ) (v : Fin K → ℕ) (j : ℕ) : Set unitInterval :=
  if h : j < K then {u | draw u (M ⟨j, h⟩) = v ⟨j, h⟩} else Set.univ

lemma cyl_eq_pi (K : ℕ) (M : Fin K → ℕ) (v : Fin K → ℕ) :
    cyl K M v = Set.pi (↑(Finset.range K)) (tset K M v) := by
  ext ω
  simp only [cyl, Set.mem_ofPred_eq, Set.mem_pi, Finset.coe_range, Set.mem_Iio, tset]
  constructor
  · intro h j hj
    rw [dif_pos hj]
    exact h ⟨j, hj⟩
  · intro h i
    have := h i.1 i.2
    rw [dif_pos i.2] at this
    exact this

lemma tset_measurable (K : ℕ) (M : Fin K → ℕ) (v : Fin K → ℕ) (j : ℕ) :
    MeasurableSet (tset K M v j) := by
  unfold tset
  split_ifs
  · exact level_measurable _ _
  · exact MeasurableSet.univ

lemma cyl_measurable (K : ℕ) (M : Fin K → ℕ) (v : Fin K → ℕ) :
    MeasurableSet (cyl K M v) := by
  rw [cyl_eq_pi]
  exact MeasurableSet.pi (Finset.range K).countable_toSet
    (fun j _ => tset_measurable K M v j)

lemma cyl_measure (K : ℕ) (M : Fin K → ℕ) (hM : ∀ i, 0 < M i) (v : Fin K → ℕ)
    (hv : ∀ i, v i < M i) :
    coinLaw (cyl K M v) = ENNReal.ofReal ((∏ i, (M i : ℝ))⁻¹) := by
  rw [cyl_eq_pi]
  unfold coinLaw
  rw [Measure.infinitePi_pi (μ := fun _ : ℕ => (volume : Measure unitInterval))
    (mt := fun j _ => tset_measurable K M v j)]
  rw [← Fin.prod_univ_eq_prod_range (fun j => volume (tset K M v j)) K]
  have : ∀ i : Fin K, volume (tset K M v (i : ℕ)) = ENNReal.ofReal ((M i : ℝ)⁻¹) := by
    intro i
    unfold tset
    rw [dif_pos i.2]
    exact level_volume (hM i) (hv i)
  rw [Finset.prod_congr rfl (fun i _ => this i), ← Finset.prod_inv_distrib,
    ENNReal.ofReal_prod_of_nonneg (fun i _ => by positivity)]

theorem main (K : ℕ) (M : Fin K → ℕ) (hM : ∀ i, 0 < M i) (E : (Fin K → ℕ) → Prop) :
    coinLaw {ω : Coins | E (fun i => draw (ω i) (M i))} =
      ENNReal.ofReal (unifProb (Fintype.piFinset fun i => Finset.range (M i)) E) := by
  classical
  set S := Fintype.piFinset fun i => Finset.range (M i) with hS
  set F := S.filter E with hF
  have hset : {ω : Coins | E (fun i => draw (ω i) (M i))} = ⋃ v ∈ F, cyl K M v := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, exists_prop, cyl, hF, Finset.mem_filter, hS,
      Fintype.mem_piFinset, Finset.mem_range]
    constructor
    · intro h
      exact ⟨fun i => draw (ω i) (M i), ⟨fun i => draw_lt _ (hM i), h⟩, fun i => rfl⟩
    · rintro ⟨v, ⟨_, hE⟩, hv⟩
      have : (fun i : Fin K => draw (ω i) (M i)) = v := funext hv
      rw [this]; exact hE
  have hdisj : Set.PairwiseDisjoint (↑F) (cyl K M) := by
    intro v _ w _ hvw
    rw [Function.onFun, Set.disjoint_left]
    intro ω hv hw
    apply hvw
    funext i
    rw [← hv i, ← hw i]
  rw [hset, measure_biUnion_finset hdisj (fun v _ => cyl_measurable K M v)]
  have hval : ∀ v ∈ F, coinLaw (cyl K M v) = ENNReal.ofReal ((∏ i, (M i : ℝ))⁻¹) := by
    intro v hv
    rw [hF, Finset.mem_filter, hS, Fintype.mem_piFinset] at hv
    exact cyl_measure K M hM v (fun i => Finset.mem_range.mp (hv.1 i))
  rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
  have hScard : (S.card : ℝ) = ∏ i, (M i : ℝ) := by
    rw [hS, Fintype.card_piFinset]; push_cast; simp
  have hpos : (0 : ℝ) ≤ (∏ i, (M i : ℝ))⁻¹ := by positivity
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  congr 1
  unfold unifProb
  rw [hScard, div_eq_mul_inv]


theorem uniformVec_prob (K m : ℕ) (hm : 0 < m) (E : (Fin K → ℕ) → Prop) :
    (Sampler.uniformVec K m).prob E =
      unifProb (Fintype.piFinset fun _ : Fin K => Finset.range m) E := by
  have h1 := (RecoveryStorage3SUM.Sampler.coinLaw_run (Sampler.uniformVec K m) E 0).2
  have h2 := main K (fun _ => m) (fun _ => hm) E
  have hset : {ω : Coins | E ((Sampler.uniformVec K m).run ω 0).1} =
      {ω : Coins | E (fun i => draw (ω i) m)} := by
    ext ω
    simp only [Sampler.uniformVec_run, zero_add]
  rw [hset, h2] at h1
  have hu : 0 ≤ unifProb (Fintype.piFinset fun _ : Fin K => Finset.range m) E := by
    unfold unifProb; positivity
  exact ((ENNReal.ofReal_eq_ofReal_iff (Sampler.prob_nonneg _ _) hu).mp h1.symm)

end RS3_ACU

open MatroidSensOracle RecoveryStorage3SUM.Adaptive RecoveryStorage3SUM.Sampler

theorem solution (K m : ℕ) (hm : 0 < m)
    (E : (Fin K → ℕ) → Prop) :
    (Sampler.uniformVec K m).prob E =
      unifProb (Fintype.piFinset fun _ : Fin K => Finset.range m) E :=
  RS3_ACU.uniformVec_prob K m hm E
