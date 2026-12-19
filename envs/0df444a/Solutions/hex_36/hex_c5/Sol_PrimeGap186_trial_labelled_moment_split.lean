-- Prove2me | solution 1 for PrimeGap186.trial_labelled_moment_split
-- status  : ACCEPTED   (prove)
-- author  : @Rasmus Østergaard
-- created : 2026-12-19T16:10:58.460814+00:00
-- url     : https://prove2.me/submissions/de7d0859-7009-475a-8d2e-e1891da1dc55

import Mathlib
import Definitions.hex_96.hex_42.Def_PrimeGaps186Defs
import Theorems.hex_f9.hex_19.Thm_PrimeGap186_trial_distinguished_moment
import Theorems.hex_64.hex_ac.Thm_PrimeGap186_trial_moment_single_coordinate
open MeasureTheory Set PrimeGap186
private def splits186 (s : List ℕ) : List (ℕ × List ℕ) :=
  s.foldr (fun a l => l.map (fun p => (p.1,a::p.2)) ++ l.map (fun p => (a+p.1,p.2))) [(0,[])]

private lemma expand186 (s : List ℕ) (f : ℕ → Multiset ℕ → ℝ) :
    (((s : Multiset ℕ).antidiagonal).map (fun p => f p.1.sum p.2)).sum =
    ((splits186 s).map (fun p => f p.1 p.2)).sum := by
  induction s generalizing f with
  | nil => simp [splits186]
  | cons a s ih =>
    change (((a ::ₘ (s : Multiset ℕ)).antidiagonal).map _).sum = _
    rw [Multiset.antidiagonal_cons,Multiset.map_add,Multiset.sum_add]
    simp only [Multiset.map_map,Function.comp_apply,Prod.map,id_eq,Multiset.sum_cons]
    have h : splits186 (a::s) = (splits186 s).map (fun p => (p.1,a::p.2)) ++
        (splits186 s).map (fun p => (a+p.1,p.2)) := rfl
    rw [h,List.map_append,List.sum_append]
    simp only [List.map_map,Function.comp_def]
    exact congrArg₂ (· + ·) (ih (fun u v => f u (a ::ₘ v))) (ih (fun u v => f (a+u) v))

private lemma powers186 (t : ℝ) (s : Multiset ℕ) :
    (s.map (fun v => t ^ v)).prod = t ^ s.sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons e s ih => simp [ih,pow_add]

private lemma swap186 (l : List (ℕ × List ℕ)) (r : ℕ) (f : ℕ → (ℕ × List ℕ) → ℝ) :
    (∑ i ∈ Finset.range (r+1), (l.map (f i)).sum) =
      (l.map (fun p => ∑ i ∈ Finset.range (r+1), f i p)).sum := by
  induction l with
  | nil => simp
  | cons a l ih => simp only [List.map_cons,List.sum_cons,Finset.sum_add_distrib,ih]

private lemma fin186 {N r : ℕ} (hr : r < N) (f : Fin N → ℝ) (g : ℕ → ℝ)
    (h : ∀ i : Fin N, i.val ≤ r → f i = g i.val) :
    (∑ j : Fin N with j.val ≤ r, f j) = ∑ i ∈ Finset.range (r+1), g i := by
  refine Finset.sum_bij (fun i _ => i.val) ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_filter.mp hi).2)
  · intro i _ j _ he
    exact Fin.ext he
  · intro i hi
    have := Finset.mem_range.mp hi
    exact ⟨⟨i,by omega⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,by dsimp;omega⟩,rfl⟩
  · exact fun i hi => h i (Finset.mem_filter.mp hi).2

set_option maxHeartbeats 2400000 in
theorem solution (N d r e : ℕ) (hr : r < N) (a t : Fin N → ℝ) (s : List ℕ) :
    let M := fun n => Nat.rec (motive := fun _ => ℕ → Multiset ℕ → ℝ)
        (fun r s => if r = 0 then (s.map (fun _ => (0:ℝ))).prod else 0)
        (fun _ m r s => ∑ j : Fin N with j.val ≤ r, a j *
          (s.antidiagonal.map (fun p =>
            (p.1.map (fun v => t j ^ v)).prod * m (r - j.val) p.2)).sum) n
    let splits := s.foldr (fun a (l : List (ℕ × List ℕ)) =>
      l.map (fun p => (p.1,a::p.2)) ++ l.map (fun p => (a+p.1,p.2))) [(0,[])]
    M (d+1) r (e ::ₘ (s : Multiset ℕ)) = ((d+1 : ℕ) : ℝ) *
      (splits.map (fun p => ∑ i ∈ Finset.range (r+1),
        M 1 i {e+p.1} * M d (r-i) p.2)).sum := by
  intro M splits
  have hh : M (d+1) r (e ::ₘ (s : Multiset ℕ)) = _ :=
    trial_distinguished_moment N d r e a t s
  rw [hh]
  congr 1
  let f := fun (i : ℕ) (p : ℕ × List ℕ) => M 1 i {e+p.1} * M d (r-i) p.2
  rw [←show (∑ i ∈ Finset.range (r+1), (splits.map (f i)).sum) = _ from swap186 splits r f]
  apply fin186 hr
  intro i _
  change a i * t i ^ e * (((s : Multiset ℕ).antidiagonal).map
    (fun p => (p.1.map (fun v => t i ^ v)).prod * M d (r-i.val) p.2)).sum = _
  simp_rw [powers186]
  rw [expand186 s (fun u v => t i ^ u * M d (r-i.val) v),←List.sum_map_mul_left]
  apply congrArg List.sum
  apply List.map_congr_left
  intro p _
  have h1 : M 1 i.val {e+p.1} = _ := trial_moment_single_coordinate N a t i {e+p.1}
  unfold f
  rw [h1,Multiset.sum_singleton,pow_add]
  ring
