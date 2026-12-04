-- Prove2me | solution 1 for Kyprianou.Ch07.discountedRewardsSplitAtFirstEntryV1
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-03T20:09:45.357148+00:00
-- url     : https://prove2.me/submissions/7e43c1ba-d985-4273-b805-8924490c2b97

import Mathlib.MeasureTheory.Integral.Lebesgue.Add
import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
import Mathlib.Topology.Algebra.InfiniteSum.ENNReal
import Mathlib.Tactic
open MeasureTheory Set
open scoped ENNReal
set_option autoImplicit false

theorem solution {Ω : Type} [MeasurableSpace Ω]
    (P : Measure Ω) (A : ℕ → Set Ω) (hA : ∀ n, MeasurableSet (A n))
    (F : ℕ → Ω → ℝ≥0∞) (hF : ∀ n, Measurable (F n)) (r : ℝ≥0∞) :
    let E (k : ℕ) := A k \ ⋃ j : Fin k, A j
    let T (n : ℕ) := {ω : Ω | ∀ j ≤ n, ω ∉ A j}
    (∑' n, r^n * ∫⁻ ω, F n ω ∂P) =
      (∑' n, r^n * ∫⁻ ω in T n, F n ω ∂P) +
        ∑' k : ℕ, r^k * ∑' m : ℕ, r^m * ∫⁻ ω in E k, F (k+m) ω ∂P := by


  classical
  let E (k : ℕ) := A k \ ⋃ j : Fin k, A j
  let T (n : ℕ) := {ω : Ω | ∀ j ≤ n, ω ∉ A j}
  let D (n k : ℕ) : Set Ω := if k ≤ n then E k else ∅
  have hE (k : ℕ) : MeasurableSet (E k) := (hA k).diff (MeasurableSet.iUnion fun j => hA j)
  have hT (n : ℕ) : MeasurableSet (T n) := by
    have h : T n = ⋂ j : Fin (n+1), (A j)ᶜ := by
      ext ω
      simp only [T,Set.mem_setOf_eq,Set.mem_iInter,Set.mem_compl_iff]
      exact ⟨fun h j => h j (Nat.le_of_lt_succ j.isLt),fun h j hj => h ⟨j,Nat.lt_succ_of_le hj⟩⟩
    rw [h]
    exact MeasurableSet.iInter fun j => (hA j).compl
  have hD (n k : ℕ) : MeasurableSet (D n k) := by
    dsimp only [D]; split_ifs
    · exact hE k
    · exact MeasurableSet.empty
  have hdisj : Pairwise (Function.onFun Disjoint E) := by
    intro j k hjk
    apply Set.disjoint_left.mpr
    intro w hwj hwk
    rcases lt_or_gt_of_ne hjk with hlt|hlt
    · exact hwk.2 (Set.mem_iUnion.mpr ⟨⟨j,hlt⟩,hwj.1⟩)
    · exact hwj.2 (Set.mem_iUnion.mpr ⟨⟨k,hlt⟩,hwk.1⟩)
  have hPt (n : ℕ) (w : Ω) :
      F n w = (T n).indicator (F n) w + ∑' k, (D n k).indicator (F n) w := by
    by_cases h : w ∈ T n
    · rw [Set.indicator_of_mem h]
      have he (k : ℕ) : (D n k).indicator (F n) w = 0 := by
        apply Set.indicator_of_notMem
        by_cases hk : k ≤ n
        · rw [show D n k = E k from if_pos hk]
          exact fun hi => h k hk hi.1
        · rw [show D n k = ∅ from if_neg hk]
          exact Set.notMem_empty _
      simp only [he,tsum_zero,add_zero]
    · have hx : ∃ k, k ≤ n ∧ w ∈ A k := by
        by_contra! h'
        apply h
        exact fun k hk => h' k hk
      let k := Nat.find hx
      have hk : k ≤ n ∧ w ∈ A k := Nat.find_spec hx
      have hE' : w ∈ E k := by
        refine ⟨hk.2,?_⟩
        intro he
        obtain ⟨j,hj⟩ := Set.mem_iUnion.mp he
        exact Nat.find_min hx j.isLt ⟨(Nat.le_of_lt j.isLt).trans hk.1,hj⟩
      have hm : w ∈ D n k := by rw [show D n k = E k from if_pos hk.1]; exact hE'
      have he (j : ℕ) (hj : j ≠ k) : (D n j).indicator (F n) w=0 := by
        apply Set.indicator_of_notMem
        by_cases h' : j ≤ n
        · rw [show D n j = E j from if_pos h']
          exact fun hh => (Set.disjoint_left.mp (hdisj hj)) hh hE'
        · rw [show D n j = ∅ from if_neg h']
          exact Set.notMem_empty _
      rw [Set.indicator_of_notMem h,zero_add,tsum_eq_single k he,Set.indicator_of_mem hm]
  have hPlus (n : ℕ) : (∫⁻ ω, F n ω ∂P) =
      (∫⁻ ω in T n, F n ω ∂P) + ∑' k, ∫⁻ ω in D n k, F n ω ∂P := by
    have he : (∫⁻ w, F n w ∂P) =
        ∫⁻ w, (T n).indicator (F n) w + ∑' k, (D n k).indicator (F n) w ∂P :=
      lintegral_congr (hPt n)
    rw [he]
    rw [lintegral_add_left ((hF n).indicator (hT n)),
      lintegral_tsum (fun k => ((hF n).indicator (hD n k)).aemeasurable),lintegral_indicator (hT n)]
    simp_rw [lintegral_indicator (hD n _)]
  have hShift (k : ℕ) :
      (∑' n, r^n * ∫⁻ ω in D n k, F n ω ∂P) =
        r^k * ∑' m, r^m * ∫⁻ ω in E k, F (k+m) ω ∂P := by
    let p (n : ℕ) := r^n * ∫⁻ ω in D n k, F n ω ∂P
    have hz (n : ℕ) (hn : n ∈ Finset.range k) : p n = 0 := by
      have hk : ¬k ≤ n := Nat.not_le_of_lt (Finset.mem_range.mp hn)
      simp [p,D,if_neg hk]
    have hs : (∑' n, p n) = ∑' m, p (m+k) := by
      have hh := Summable.sum_add_tsum_nat_add' (f := p) (k := k) ENNReal.summable
      simpa only [Finset.sum_eq_zero hz,zero_add] using hh.symm
    rw [show (∑' n, r^n * ∫⁻ ω in D n k, F n ω ∂P) = ∑' n, p n from rfl,hs,
      ← ENNReal.tsum_mul_left]
    congr 1
    funext m
    have hd : D (m+k) k = E k := if_pos (by omega)
    dsimp only [p]
    rw [hd, Nat.add_comm m k,pow_add,mul_assoc]
  change (∑' n, r^n * ∫⁻ ω, F n ω ∂P) =
      (∑' n, r^n * ∫⁻ ω in T n, F n ω ∂P) +
        ∑' k : ℕ, r^k * ∑' m : ℕ, r^m * ∫⁻ ω in E k, F (k+m) ω ∂P
  simp only [hPlus,mul_add,ENNReal.tsum_add]
  congr 1
  calc
    _ = ∑' n, ∑' k, r^n * ∫⁻ ω in D n k, F n ω ∂P := by simp only [ENNReal.tsum_mul_left]
    _ = ∑' k, ∑' n, r^n * ∫⁻ ω in D n k, F n ω ∂P := ENNReal.tsum_comm
    _ = _ := tsum_congr hShift

