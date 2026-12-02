-- Prove2me | solution 1 for NestedSeatAlloc.ProbCond.lemma2_cond_right_deriv
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:19:34.581902+00:00
-- url     : https://prove2.me/submissions/8a2857ce-a0ff-4e5d-9c94-924fc321c115

import Mathlib
import Definitions.hex_3a.hex_ee.Def_NestedSeatAlloc_IntPolicy_Model
import Definitions.hex_12.hex_41.Def_NestedSeatAlloc_ProbCond_Model
import Theorems.hex_8f.hex_39.Thm_NestedSeatAlloc_IntPolicy_conditionalRevenue_succ_expected_piecewise_prob
import Theorems.hex_34.hex_1c.Thm_NestedSeatAlloc_ProbCond_corollary2_right_deriv
import Theorems.hex_f0.hex_90.Thm_NestedSeatAlloc_ProbCond_eq27_er1_one_sided_derivs

set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace Round5DocsTransport
open MeasureTheory ProbabilityTheory
local notation "IP" => NestedSeatAlloc.IntPolicy.revenue
local notation "PC" => NestedSeatAlloc.ProbCond.revenue
lemma revenue_eq (f p x : ℕ → ℝ) (k : ℕ) (s : ℝ) : PC f p x k s = IP f p x k s := by
  induction k using Nat.twoStepInduction generalizing s with
  | zero => rfl
  | one => rfl
  | more k ih ih2 =>
    simp only [NestedSeatAlloc.ProbCond.revenue, NestedSeatAlloc.IntPolicy.revenue]
    split_ifs <;> simp only [ih2]
lemma exp_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (f p : ℕ → ℝ) (k : ℕ) :
    NestedSeatAlloc.ProbCond.expRevenue P X f p k = NestedSeatAlloc.IntPolicy.expRevenue P X f p k := by
  funext s
  unfold NestedSeatAlloc.ProbCond.expRevenue NestedSeatAlloc.IntPolicy.expRevenue
  apply integral_congr_ae
  filter_upwards [] with ω
  exact revenue_eq f p (fun i => X i ω) k s
lemma cond_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : ℕ → Ω → ℝ)
    (f p : ℕ → ℝ) (k : ℕ) (y : ℝ) :
    NestedSeatAlloc.ProbCond.condRevenue P X f p k y = NestedSeatAlloc.IntPolicy.condRevenue P X f p k y := by
  funext s
  unfold NestedSeatAlloc.ProbCond.condRevenue NestedSeatAlloc.IntPolicy.condRevenue
  apply integral_congr_ae
  filter_upwards [] with ω
  exact revenue_eq f p (Function.update (fun i => X i ω) k y) k s
end Round5DocsTransport

namespace Round5DocsCondDeriv
open MeasureTheory ProbabilityTheory NestedSeatAlloc.ProbCond

theorem nest_succ {Ω : Type*} (X : ℕ → Ω → ℝ) (p : ℕ → ℝ) (k : ℕ) :
    nestEvent X p k ∩ {ω | p (k + 1) < ∑ i ∈ Finset.Icc 1 (k + 1), X i ω} =
      nestEvent X p (k + 1) := by
  ext ω
  simp only [nestEvent, Set.mem_inter_iff, Set.mem_setOf_eq, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2⟩ j ⟨hj1, hj2⟩
    rcases Nat.lt_or_ge j (k + 1) with h | h
    · exact h1 j ⟨hj1, by omega⟩
    · obtain rfl : j = k + 1 := by omega
      exact h2
  · intro h
    exact ⟨fun j hj => h j ⟨hj.1, by omega⟩, h (k + 1) ⟨by omega, le_rfl⟩⟩

theorem f1_pos {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ) (hM : IsSeatModel P X f) (h31 : ProbCondition P X f p) :
    0 < f 1 := by
  haveI := hM.isProb
  have h := h31 1 le_rfl
  have hlt := hM.fare_strictAnti 1 le_rfl
  have hle : P.real (nestEvent X p 1) ≤ 1 := measureReal_le_one
  have hge : 0 ≤ P.real (nestEvent X p 1) := measureReal_nonneg
  by_contra hneg
  push_neg at hneg
  nlinarith

theorem p_mono {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ) (hM : IsSeatModel P X f) (h31 : ProbCondition P X f p)
    (k : ℕ) (hk : 1 ≤ k) : p k ≤ p (k + 1) := by
  by_contra hlt
  push_neg at hlt
  have hset : nestEvent X p (k + 1) = nestEvent X p k := by
    rw [← nest_succ]
    ext ω
    simp only [Set.mem_inter_iff, Set.mem_setOf_eq, and_iff_left_iff_imp]
    intro hω
    have hk' := hω k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
    rw [Finset.sum_Icc_succ_top (by omega)]
    linarith [hM.nonneg (k + 1) ω]
  have e1 := h31 k hk
  have e2 := h31 (k + 1) (by omega)
  rw [hset, e1] at e2
  linarith [hM.fare_strictAnti (k + 1) (by omega)]

theorem late_derivative {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ) (hM : IsSeatModel P X f) (hp : IsProtectionPolicy p)
    (h31 : ProbCondition P X f p) (k : ℕ) (hk : 1 ≤ k) (t : ℝ) (ht : p k ≤ t) :
    HasDerivWithinAt (expRevenue P X f p k)
      (f 1 * P.real (nestEvent X p k ∩ {ω | t < ∑ i ∈ Finset.Icc 1 k, X i ω}))
      (Set.Ici t) t := by
  letI : IsProbabilityMeasure P := hM.isProb
  by_cases hk1 : k = 1
  · subst k
    have hd := (eq27_er1_one_sided_derivs P X f p (hM.meas 1) (hM.nonneg 1)
      (f1_pos P X f p hM h31).le).2.1 t ((hp 1 le_rfl).trans ht)
    have hn : nestEvent X p 1 = {ω | p 1 < X 1 ω} := by
      ext ω
      simp [nestEvent]
    have he : {ω | t < X 1 ω} =
        nestEvent X p 1 ∩ {ω | t < ∑ i ∈ Finset.Icc 1 1, X i ω} := by
      rw [hn]
      ext ω
      simp only [Finset.Icc_self, Finset.sum_singleton, Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨lt_of_le_of_lt ht h, h⟩, fun h => h.2⟩
    rwa [he] at hd
  · have hm : 1 ≤ k - 1 := by omega
    have heq : k - 1 + 1 = k := Nat.sub_add_cancel hk
    have htprev : p (k - 1) ≤ t := by
      have hmono := p_mono P X f p hM h31 (k - 1) hm
      rw [heq] at hmono
      exact hmono.trans ht
    have hd := corollary2_right_deriv P X f p hM hp h31 (k - 1) hm t htprev
    have hn : nestEvent X p (k - 1) ∩
        {ω | p k < ∑ i ∈ Finset.Icc 1 k, X i ω} = nestEvent X p k := by
      simpa only [heq] using nest_succ X p (k - 1)
    have he : nestEvent X p (k - 1) ∩ {ω | t < ∑ i ∈ Finset.Icc 1 k, X i ω} =
        nestEvent X p k ∩ {ω | t < ∑ i ∈ Finset.Icc 1 k, X i ω} := by
      rw [← hn]
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      exact ⟨fun h => ⟨⟨h.1, lt_of_le_of_lt ht h.2⟩, h.2⟩,
        fun h => ⟨h.1.1, h.2⟩⟩
    simpa only [heq, he] using hd

end Round5DocsCondDeriv

open MeasureTheory ProbabilityTheory Filter Topology NestedSeatAlloc.ProbCond

theorem solution {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    (X : ℕ → Ω → ℝ) (f p : ℕ → ℝ) (hM : IsSeatModel P X f) (hp : IsProtectionPolicy p)
    (h31 : ProbCondition P X f p) :
    ∀ k, 1 ≤ k → ∀ y, 0 ≤ y → ∀ s, p k ≤ s →
      HasDerivWithinAt (condRevenue P X f p (k + 1) y)
        (f 1 * P.real (nestEvent X p k ∩ {ω | s < (∑ i ∈ Finset.Icc 1 k, X i ω) + y}))
        (Set.Ici s) s := by
  letI : IsProbabilityMeasure P := hM.isProb
  have hMi : NestedSeatAlloc.IntPolicy.IsSeatModel P X f :=
    ⟨hM.isProb, hM.meas, hM.indep, hM.nonneg, hM.fare_strictAnti⟩
  intro k hk y hy s hs
  have hformula (t : ℝ) : condRevenue P X f p (k + 1) y t =
      (if t < p k then expRevenue P X f p k t
       else if t < p k + y then
         (t - p k) * f (k + 1) + expRevenue P X f p k (p k)
       else y * f (k + 1) + expRevenue P X f p k (t - y)) := by
    simpa only [Round5DocsTransport.cond_eq, Round5DocsTransport.exp_eq] using
      NestedSeatAlloc.IntPolicy.conditionalRevenue_succ_expected_piecewise_prob
        P X f p hMi k hk y t
  by_cases hboundary : s < p k + y
  · have hevent : nestEvent X p k ∩
        {ω | s < (∑ i ∈ Finset.Icc 1 k, X i ω) + y} = nestEvent X p k := by
      ext ω
      constructor
      · exact fun h => h.1
      · intro h
        refine ⟨h, ?_⟩
        have hlast := h k (Finset.mem_Icc.mpr ⟨hk, le_rfl⟩)
        change s < (∑ i ∈ Finset.Icc 1 k, X i ω) + y
        linarith
    rw [hevent, h31 k hk]
    have hd : HasDerivWithinAt
        (fun t : ℝ => (t - p k) * f (k + 1) + expRevenue P X f p k (p k))
        (f (k + 1)) (Set.Ici s) s := by
      simpa using ((((hasDerivAt_id s).sub_const (p k)).mul_const (f (k + 1))).add_const
        (expRevenue P X f p k (p k))).hasDerivWithinAt
    apply hd.congr_of_eventuallyEq
    · filter_upwards [self_mem_nhdsWithin,
        (eventually_lt_nhds hboundary).filter_mono nhdsWithin_le_nhds] with t ht htb
      rw [hformula t, if_neg (not_lt.mpr (hs.trans ht)), if_pos htb]
    · rw [hformula s, if_neg (not_lt.mpr hs), if_pos hboundary]
  · have hb : p k + y ≤ s := le_of_not_gt hboundary
    have hd := Round5DocsCondDeriv.late_derivative P X f p hM hp h31 k hk
      (s - y) (by linarith)
    have hm : Set.MapsTo (fun t : ℝ => t - y) (Set.Ici s) (Set.Ici (s - y)) :=
      fun t ht => sub_le_sub_right ht y
    have hc : HasDerivWithinAt (fun t : ℝ => expRevenue P X f p k (t - y))
        (f 1 * P.real (nestEvent X p k ∩
          {ω | s - y < ∑ i ∈ Finset.Icc 1 k, X i ω})) (Set.Ici s) s := by
      simpa only [Function.comp_def, id_eq, mul_one] using!
        hd.comp s ((hasDerivAt_id s).sub_const y).hasDerivWithinAt hm
    have hc' := hc.const_add (y * f (k + 1))
    have hevent : nestEvent X p k ∩ {ω | s - y < ∑ i ∈ Finset.Icc 1 k, X i ω} =
        nestEvent X p k ∩ {ω | s < (∑ i ∈ Finset.Icc 1 k, X i ω) + y} := by
      ext ω
      simp only [Set.mem_inter_iff, Set.mem_setOf_eq]
      constructor <;> rintro ⟨hN, ht⟩ <;> refine ⟨hN, ?_⟩ <;> linarith
    rw [hevent] at hc'
    apply hc'.congr_of_mem (f₁ := condRevenue P X f p (k + 1) y)
    · intro t ht
      have ht0 : p k ≤ t := hs.trans ht
      have ht1 : p k + y ≤ t := hb.trans ht
      rw [hformula t, if_neg (not_lt.mpr ht0), if_neg (not_lt.mpr ht1)]
    · exact (show s ∈ Set.Ici s from le_refl s)
