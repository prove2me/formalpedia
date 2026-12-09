-- Prove2me | solution 1 for Renaud2019.Parisian.Bridges.orderedLocallyFiniteTimes
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-09T00:16:51.479946+00:00
-- url     : https://prove2.me/submissions/b604c558-cd7c-4bd2-a349-47283359c2ea

import Mathlib.Topology.Instances.NNReal.Lemmas
import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Topology.Order.MonotoneConvergence

open Set Filter
open scoped NNReal Topology

theorem solution (S : Set ℝ≥0)
    (hpos : S ⊆ Ioi 0)
    (hfin : ∀ a : ℝ≥0, (S ∩ Iic a).Finite)
    (hunb : ∀ a : ℝ≥0, ∃ s ∈ S, a < s) :
    ∃ T : ℕ → ℝ≥0, 0 < T 0 ∧ StrictMono T ∧ Tendsto T atTop atTop ∧ range T = S := by
  classical
  have least (U : Set ℝ≥0) (hUS : U ⊆ S) (hne : U.Nonempty) :
      ∃ s : ℝ≥0, IsLeast U s := by
    obtain ⟨a, ha⟩ := hne
    let V := (hfin a).subset (show U ∩ Iic a ⊆ S ∩ Iic a from fun _ h => ⟨hUS h.1,h.2⟩)
    let F := V.toFinset
    have hF : F.Nonempty := ⟨a, by simpa [F] using ha⟩
    refine ⟨F.min' hF, ?_, ?_⟩
    · have h := Finset.min'_mem F hF
      exact (V.mem_toFinset.mp h).1
    · intro s hs
      by_cases h : s ≤ a
      · exact Finset.min'_le F s (V.mem_toFinset.mpr ⟨hs,h⟩)
      · exact (Finset.min'_le F a (V.mem_toFinset.mpr ⟨ha,mem_Iic.mpr le_rfl⟩)).trans
          (le_of_not_ge h)
  let a₀ := Classical.choose (least S Subset.rfl (by obtain ⟨x,hx,_⟩ := hunb 0; exact ⟨x,hx⟩))
  have ha₀ : IsLeast S a₀ := Classical.choose_spec (least S Subset.rfl (by
    obtain ⟨x,hx,_⟩ := hunb 0; exact ⟨x,hx⟩))
  have hnext (x : ℝ≥0) : ∃ s, IsLeast (S ∩ Ioi x) s := by
    apply least _ inter_subset_left
    obtain ⟨u,hu,hxu⟩ := hunb x
    exact ⟨u,hu,hxu⟩
  let next (x : ℝ≥0) := Classical.choose (hnext x)
  have hn (x : ℝ≥0) : IsLeast (S ∩ Ioi x) (next x) := Classical.choose_spec (hnext x)
  let T (n : ℕ) : ℝ≥0 := Nat.rec (motive := fun _ => ℝ≥0) a₀ (fun _ x => next x) n
  have htS (n : ℕ) : T n ∈ S := by
    cases n with
    | zero => exact ha₀.1
    | succ n => exact (hn (T n)).1.1
  have htM : StrictMono T := strictMono_nat_of_lt_succ (fun n => (hn (T n)).1.2)
  have hlarge (b : ℝ≥0) : ∃ n, b < T n := by
    by_contra hn
    have hsub : range T ⊆ S ∩ Iic b := by
      rintro _ ⟨n,rfl⟩
      exact ⟨htS n, le_of_not_gt (fun h => hn ⟨n,h⟩)⟩
    exact (Set.infinite_range_of_injective htM.injective) ((hfin b).subset hsub)
  have hlim : Tendsto T atTop atTop := by
    apply tendsto_atTop.2
    intro b
    obtain ⟨n,hn⟩ := hlarge b
    filter_upwards [eventually_ge_atTop n] with m hm
    exact hn.le.trans (htM.monotone hm)
  refine ⟨T, hpos ha₀.1, htM, hlim, ?_⟩
  apply Subset.antisymm
  · rintro _ ⟨n,rfl⟩
    exact htS n
  · intro s hs
    have hp : ∃ n, s ≤ T n := by obtain ⟨n,hn⟩ := hlarge s; exact ⟨n,hn.le⟩
    let n := Nat.find hp
    have ih : s ≤ T n := Nat.find_spec hp
    refine ⟨n, le_antisymm ?_ ih⟩
    cases h : n with
    | zero => exact ha₀.2 hs
    | succ m =>
      have hmn : m < Nat.find hp := by change m < n; rw [h]; omega
      have hm : T m < s := lt_of_not_ge (Nat.find_min hp hmn)
      exact (hn (T m)).2 ⟨hs,hm⟩
