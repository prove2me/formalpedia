-- Prove2me | solution 1 for Kyprianou.Ch07.Bridges.fellerTruncatedRatiosPointwiseBounds
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-11-30T07:12:18.205863+00:00
-- url     : https://prove2.me/submissions/69fe93bf-e493-428e-b973-9cfe27fbf11b

import Mathlib.Analysis.PSeries
import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.Tactic
open MeasureTheory Filter Set
open scoped ENNReal BigOperators Topology
set_option autoImplicit false

theorem solution (a : Nat → Real) (ha : ∀ n, 0 < a n)
    (hr : Monotone (fun n => a n / ((n:Real)+1)))
    (hat : Tendsto a atTop atTop) (x : Real) (hx : 0 ≤ x) :
    let f (n : Nat) := if x ≤ a n then x/a n else 0
    let C : ENNReal := 1+∑' n, (if a n < x then 1 else 0)
    (∀ n : Nat, ENNReal.ofReal (((n:Real)+1)*f n) ≤ C) ∧
    (∑' n : Nat, ENNReal.ofReal ((f n)^2)) ≤ 2*C := by
  classical
  dsimp only
  let f (n : Nat) := if x ≤ a n then x/a n else 0
  let C : ENNReal := 1+∑' n, (if a n < x then 1 else 0)
  obtain ⟨N,hN⟩ := eventually_atTop.1 (tendsto_atTop.1 hat x)
  have hex : ∃ n, x ≤ a n := ⟨N,hN N le_rfl⟩
  let m := Nat.find hex
  have hm : x ≤ a m := Nat.find_spec hex
  have hprev (n : Nat) (hn : n < m) : a n < x := by
    exact lt_of_not_ge (Nat.find_min hex hn)
  have hf (n : Nat) (hn : m ≤ n) : f n ≤ ((m:Real)+1)/((n:Real)+1) := by
    have hR := hr hn
    have hB : a m*((n:Real)+1) ≤ a n*((m:Real)+1) :=
      (div_le_div_iff₀ (by positivity) (by positivity)).1 hR
    by_cases h : x ≤ a n
    · rw [show f n=x/a n from if_pos h]
      apply (div_le_div_iff₀ (ha n) (by positivity)).2
      rw [mul_comm ((m:Real)+1)]
      exact (mul_le_mul_of_nonneg_right hm (by positivity)).trans hB
    · rw [show f n=0 from if_neg h]
      positivity
  have hf0 (n : Nat) (hn : n < m) : f n=0 := if_neg (not_le_of_gt (hprev n hn))
  have hfnon (n : Nat) : 0 ≤ f n := by
    dsimp [f]; split
    · exact div_nonneg hx (ha n).le
    · exact le_rfl
  have hC : (m:ENNReal)+1 ≤ C := by
    dsimp [C]
    have hh : (∑ n ∈ Finset.range m,(if a n < x then (1:ENNReal) else 0)) ≤
        ∑' n,(if a n < x then (1:ENNReal) else 0) := ENNReal.sum_le_tsum _
    have he : (∑ n ∈ Finset.range m,(if a n < x then (1:ENNReal) else 0))=m := by
      calc
        _ = ∑ _n ∈ Finset.range m,(1:ENNReal) :=
          Finset.sum_congr rfl fun n hn => if_pos (hprev n (Finset.mem_range.mp hn))
        _ = _ := by simp
    rw [he] at hh
    simpa [add_comm] using add_le_add_left hh 1
  have hCast : ENNReal.ofReal ((m:Real)+1) = (m:ENNReal)+1 := by
    rw [ENNReal.ofReal_add (by positivity) (by norm_num)]
    simp
  refine ⟨?_,?_⟩
  · intro n
    apply le_trans _ hC
    rw [← hCast]
    apply ENNReal.ofReal_le_ofReal
    change ((n:Real)+1)*f n ≤ (m:Real)+1
    by_cases hn : m ≤ n
    · have h := (le_div_iff₀ (by positivity : 0 < (n:Real)+1)).1 (hf n hn)
      rwa [mul_comm] at h
    · rw [hf0 n (lt_of_not_ge hn),mul_zero]; positivity
  · have hPartial (N : Nat) :
        (∑ n ∈ Finset.range N,(f n)^2) ≤ 2*((m:Real)+1) := by
      have hsplit : (∑ n ∈ Finset.range N,(f n)^2) =
          ∑ n ∈ (Finset.range N).filter (fun n => m ≤ n),(f n)^2 := by
        rw [Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro n hn
        split
        · rfl
        · rename_i h
          rw [hf0 n (lt_of_not_ge h),zero_pow (by decide : (2:Nat)≠0)]
      rw [hsplit]
      let I := (Finset.range N).filter (fun n => m ≤ n)
      change (∑ n ∈ I,(f n)^2) ≤ _
      calc
        _ ≤ ∑ n ∈ I, (((m:Real)+1)/((n:Real)+1))^2 :=
          Finset.sum_le_sum fun n hn => pow_le_pow_left₀ (hfnon n)
            (hf n (Finset.mem_filter.mp hn).2) _
        _ = ((m:Real)+1)^2 * ∑ n ∈ I, (((n:Real)+1)^2)⁻¹ := by
          rw [Finset.mul_sum]
          apply Finset.sum_congr rfl
          intro n hn
          rw [div_pow,div_eq_mul_inv]
        _ ≤ ((m:Real)+1)^2 * (2/((m:Real)+1)) := by
          gcongr
          have hinj : Set.InjOn Nat.succ ↑I := fun _ _ _ _ h => Nat.succ.inj h
          have he : I.image Nat.succ=Finset.Ioo m (N+1) := by
            ext n
            simp only [Finset.mem_image,Finset.mem_filter,Finset.mem_range,Finset.mem_Ioo,I]
            constructor
            · rintro ⟨k,⟨hk,hm'⟩,rfl⟩
              omega
            · intro hn
              exact ⟨n-1,⟨by omega,by omega⟩,by omega⟩
          have hh := sum_Ioo_inv_sq_le (α:=Real) m (N+1)
          rw [← he,Finset.sum_image hinj] at hh
          simpa only [Nat.cast_succ] using hh
        _ = _ := by field_simp
    rw [ENNReal.tsum_eq_iSup_nat]
    apply iSup_le
    intro N
    rw [← ENNReal.ofReal_sum_of_nonneg (fun n _ => sq_nonneg (f n))]
    calc
      _ ≤ ENNReal.ofReal (2*((m:Real)+1)) := ENNReal.ofReal_le_ofReal (hPartial N)
      _ = 2*((m:ENNReal)+1) := by rw [ENNReal.ofReal_mul (by norm_num),hCast]; norm_num
      _ ≤ _ := by gcongr
