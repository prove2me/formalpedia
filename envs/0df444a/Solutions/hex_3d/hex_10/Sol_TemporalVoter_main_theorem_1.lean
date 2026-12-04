-- Prove2me | solution 1 for TemporalVoter.main_theorem_1
-- status  : SKETCH_ACCEPTED   (prove)
-- author  : @holgerdell
-- created : 2026-12-04T09:39:34.077558+00:00
-- url     : https://prove2.me/submissions/c33d0ed6-7c59-443e-b39b-c264d59c0972
-- note    : a sketch -- it imports a theorem that is still Open,
--           so it depends on `sorryAx` until that child is proved.

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Floor.Ring
import Mathlib.MeasureTheory.Measure.MeasureSpace
import Theorems.hex_f0.hex_2f.Thm_TemporalVoter_theorem_1_3
import Theorems.hex_31.hex_81.Thm_TemporalVoter_conductance_sup_attained

open scoped Classical ENNReal
open TemporalVoter

private theorem cut_le_vol {V : Type} [Fintype V] (T : TemporalGraph V) (t : ℕ)
    (S : Finset V) : T.cut t S ≤ T.vol S := by
  have hsub : ((S ×ˢ Sᶜ).filter (fun p => (T.G t).Adj p.1 p.2)) ⊆
      ((S ×ˢ Finset.univ).filter (fun p => (T.G t).Adj p.1 p.2)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_true] at hp ⊢
    exact ⟨hp.1.1, hp.2⟩
  have heq : ((S ×ˢ Finset.univ).filter (fun p => (T.G t).Adj p.1 p.2)).card =
      ∑ v ∈ S, T.d v := by
    rw [Finset.card_filter, Finset.sum_product' S Finset.univ
      (fun v w => if (T.G t).Adj v w then (1 : ℕ) else 0)]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [← Finset.card_filter, ← SimpleGraph.neighborFinset_eq_filter,
      SimpleGraph.card_neighborFinset_eq_degree, T.degree_eq]
  unfold TemporalGraph.cut SpectralSparsify.Decomp.cutEdges TemporalGraph.vol
  rw [← Nat.cast_sum]
  exact_mod_cast (Finset.card_le_card hsub).trans_eq heq

private theorem interval_bounds {V : Type} [Fintype V] (T : TemporalGraph V) (a b : ℕ) :
    0 ≤ intervalCond T a b ∧ intervalCond T a b ≤ 1 := by
  have hset (S : Finset V) : 0 ≤ intervalCondSet T a b S ∧ intervalCondSet T a b S ≤ 1 := by
    have hv : 0 ≤ T.vol S := Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
    have hb (t : ℕ) : 0 ≤ condAt T t S ∧ condAt T t S ≤ 1 := by
      refine ⟨div_nonneg (Nat.cast_nonneg _) hv, ?_⟩
      by_cases h0 : T.vol S = 0
      · simp [condAt, h0]
      · exact (div_le_one (lt_of_le_of_ne hv (Ne.symm h0))).2 (cut_le_vol T t S)
    exact ⟨Real.iSup_nonneg (fun t => (hb t).1), Real.iSup_le (fun t => (hb t).2) zero_le_one⟩
  unfold intervalCond
  refine ⟨Real.iInf_nonneg (fun S => (hset S.1).1), ?_⟩
  rcases isEmpty_or_nonempty {S : Finset V // 0 < T.vol S ∧ T.vol S ≤ T.m} with h | hne
  · rw [Real.iInf_of_isEmpty]
    exact zero_le_one
  · obtain ⟨S⟩ := hne
    exact (ciInf_le ⟨0, by rintro _ ⟨A, rfl⟩; exact (hset A.1).1⟩ S).trans (hset S.1).2

private theorem window_le_interval {V : Type} [Fintype V] (T : TemporalGraph V) (D a : ℕ) :
    windowCond T D ≤ intervalCond T a (a + D - 1) :=
  ciInf_le ⟨0, by rintro _ ⟨t, rfl⟩; exact (interval_bounds T t _).1⟩ a

theorem solution : ∃ b' : ℝ, 0 < b' ∧
    ∀ (V : Type) [Fintype V] (T : TemporalGraph V), 0 < temporalConductance T →
      ∀ (k : ℕ) (σ₀ : V → Fin k), (1 / 2 : ℝ≥0∞) ≤ voterLaw T k σ₀
        {ω | ∃ t : ℕ, (t : ℝ) ≤ b' * T.m / (T.dmin * temporalConductance T) ∧
          IsConsensus (ω t)} := by
  obtain ⟨b, hb, hinterval⟩ := theorem_1_3
  refine ⟨b + 2, by positivity, ?_⟩
  intro V _ T hΦ k σ₀
  obtain ⟨D, hD, hmax⟩ := conductance_sup_attained T
  have hDr : 0 < (D : ℝ) := by exact_mod_cast hD
  let p := windowCond T D
  have hpΦ : p = temporalConductance T * D := ((eq_div_iff hDr.ne').1 hmax).symm
  have hp : 0 < p := hpΦ ▸ mul_pos hΦ hDr
  have hp1 : p ≤ 1 := (window_le_interval T D 0).trans (interval_bounds T 0 _).2
  have hV : Nonempty V := by
    by_contra! hV
    have he (a z : ℕ) : intervalCond T a z = 0 := by
      have : IsEmpty {S : Finset V // 0 < T.vol S ∧ T.vol S ≤ T.m} :=
        ⟨fun S => by
          have he : S.1 = ∅ := Finset.eq_empty_iff_forall_notMem.2 fun v _ => isEmptyElim v
          have hh := S.2.1
          simp [he, TemporalGraph.vol] at hh⟩
      unfold intervalCond
      exact Real.iInf_of_isEmpty _
    have : p = 0 := by simp [p, windowCond, he]
    linarith

  have hd : 0 < T.dmin := by
    have h : (1 : ℝ) ≤ T.dmin :=
      le_ciInf fun v => by exact_mod_cast T.one_le_d v
    linarith
  have hdm : T.dmin ≤ 2 * T.m := by
    let v : V := Classical.arbitrary V
    have hv : T.dmin ≤ (T.d v : ℝ) := ciInf_le
      ⟨0, by rintro _ ⟨u, rfl⟩; positivity⟩ v
    unfold TemporalGraph.m
    have hs : (T.d v : ℝ) ≤ ∑ u : V, (T.d u : ℝ) :=
      Finset.single_le_sum (fun u _ => show (0 : ℝ) ≤ T.d u by positivity) (Finset.mem_univ _)
    linarith
  have hm : 0 < T.m := by linarith
  let q := b * T.m / T.dmin / p
  have hq : 0 < q := by dsimp [q]; positivity
  let N := ⌈q⌉₊
  have hN : 0 < N := Nat.ceil_pos.mpr hq
  have hNcast : q ≤ (N : ℝ) := Nat.le_ceil _
  have hJ : ∃ j : ℕ, b * T.m / T.dmin ≤ ∑ ℓ ∈ Finset.range (j + 1), (fun _ => p) ℓ := by
    refine ⟨N - 1, ?_⟩
    rw [Nat.sub_add_cancel hN]
    simpa [nsmul_eq_mul] using (div_le_iff₀ hp).1 hNcast
  have hi := hinterval V T k σ₀ (fun _ => D) (fun _ => p) (fun _ => hD)
    (fun _ => ⟨hp.le, hp1⟩) (fun j => window_le_interval T D (Iminus (fun _ => D) j)) hJ
  refine hi.trans (MeasureTheory.measure_mono ?_)
  rintro ω ⟨t, ht, hc⟩
  refine ⟨t, ?_, hc⟩
  have hidx : Nat.find hJ + 1 ≤ N := by
    have hw : b * T.m / T.dmin ≤ ∑ ℓ ∈ Finset.range ((N - 1) + 1), (fun _ => p) ℓ := by
      rw [Nat.sub_add_cancel hN]
      simpa [nsmul_eq_mul] using (div_le_iff₀ hp).1 hNcast
    have := Nat.find_min' hJ hw
    omega
  have htN : (t : ℝ) ≤ (N : ℝ) * D := by
    have ht' : t ≤ (Nat.find hJ + 1) * D := by simpa [Nat.nsmul_eq_mul] using ht
    exact_mod_cast ht'.trans (Nat.mul_le_mul_right D hidx)
  have hceil : (N : ℝ) ≤ q + 1 := (Nat.ceil_lt_add_one hq.le).le
  have hqD : q * D = b * T.m / (T.dmin * temporalConductance T) := by
    dsimp [q]
    rw [hpΦ]
    field_simp [hd.ne', hΦ.ne', hDr.ne']
  have hDle : (D : ℝ) ≤ 2 * T.m / (T.dmin * temporalConductance T) := by
    apply (le_div_iff₀ (mul_pos hd hΦ)).2
    have hp_eq : (D : ℝ) * temporalConductance T = p := by rw [hpΦ, mul_comm]
    calc
      (D : ℝ) * (T.dmin * temporalConductance T) = T.dmin * p := by rw [← hp_eq]; ring
      _ ≤ T.dmin * 1 := mul_le_mul_of_nonneg_left hp1 hd.le
      _ ≤ 2 * T.m := by simpa using hdm
  calc
    (t : ℝ) ≤ (q + 1) * D := htN.trans (mul_le_mul_of_nonneg_right hceil hDr.le)
    _ ≤ (b + 2) * T.m / (T.dmin * temporalConductance T) := by
      rw [add_mul, one_mul, hqD, add_mul, add_div]
      exact add_le_add_right hDle _
