-- Prove2me | solution 1 for CarbonPricingTraffic.equilibrium_edge_loads_unique
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-17T19:26:12.05498+00:00
-- url     : https://prove2.me/submissions/84ecad7e-4c64-455e-b8e8-34b8c2a14c89

import Mathlib
import Definitions.hex_75.hex_07.Def_CarbonPricingTraffic_PiecewiseAffine


namespace CarbonPricingTraffic.Uniq

open PANetwork

variable {N : PANetwork}

theorem list_sum_eq_ite (l : List (Fin N.nE)) (hl : l.Nodup) (c : Fin N.nE → ℝ) :
    (l.map c).sum = ∑ e, if e ∈ l then c e else 0 := by
  classical
  rw [← List.sum_toFinset c hl, ← Finset.sum_filter]
  congr 1; ext e; simp

theorem pricedCost_eq (hN : N.WellFormed) (t : ℝ) (x : N.PFlow) (ip : (N.toInst hN).Path) :
    Inst.pricedCost N.tau ((N.toInst hN).single N.pathExt) (fun _ => t) x ip =
      (ip.2.1.map fun e => N.edgeCost e t (N.load x e)).sum := by
  simp only [Inst.pricedCost, Inst.single, Finset.univ_unique, Finset.sum_singleton,
    PANetwork.tau, PANetwork.pathExt, PANetwork.edgeCost]
  rw [List.sum_map_add, List.sum_map_mul_right, mul_comm]

theorem edgeCost_strictMono (hN : N.WellFormed) (t : ℝ) (e : Fin N.nE) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a < b) : N.edgeCost e t a < N.edgeCost e t b := by
  simp only [PANetwork.edgeCost]
  have := hN.2.2.2.2.2.2.2.1 e (Set.mem_Ici.2 ha) (Set.mem_Ici.2 (ha.trans hab.le)) hab
  linarith

theorem load_nonneg {x : N.PFlow} (hx : ∀ ip, 0 ≤ x ip) (e : Fin N.nE) : 0 ≤ N.load x e :=
  Finset.sum_nonneg fun ip _ => by split_ifs; exacts [hx ip, le_rfl]

/-- Path costs paired with a flow equal edge costs paired with edge loads. -/
theorem path_edge_swap (w : Fin N.nE → ℝ) (y : N.PFlow) :
    ∑ ip : (Σ i : Fin N.nI, N.SPath i), (ip.2.1.map w).sum * y ip = ∑ e, w e * N.load y e := by
  classical
  simp only [PANetwork.load, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ip _ => ?_
  rw [list_sum_eq_ite _ ip.2.2.1, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ => ?_
  split_ifs <;> simp

/-- The Wardrop variational inequality. -/
theorem we_vi (hN : N.WellFormed) (t : ℝ) {x y : N.PFlow} (hx : x ∈ N.WEq hN t)
    (hy : y ∈ (N.toInst hN).feasible) :
    ∑ e, N.edgeCost e t (N.load x e) * N.load x e ≤
      ∑ e, N.edgeCost e t (N.load x e) * N.load y e := by
  classical
  set c : Fin N.nE → ℝ := fun e => N.edgeCost e t (N.load x e) with hc
  simp only [PANetwork.WEq, Inst.WE1, Inst.WE, Set.mem_setOf_eq, Inst.IsWardrop] at hx
  obtain ⟨hxf, hw⟩ := hx
  obtain ⟨hx0, hxd⟩ : (∀ ip, 0 ≤ x ip) ∧ ∀ i', ∑ p' : N.SPath i', x ⟨i', p'⟩ = N.dem i' := hxf
  obtain ⟨hy0, hyd⟩ : (∀ ip, 0 ≤ y ip) ∧ ∀ i', ∑ p' : N.SPath i', y ⟨i', p'⟩ = N.dem i' := hy
  have hw' : ∀ (i : Fin N.nI) (p q : N.SPath i), 0 < x ⟨i, p⟩ →
      ((p.1.map c).sum) ≤ (q.1.map c).sum := by
    intro i p q hp
    have := hw i p q hp
    rwa [pricedCost_eq, pricedCost_eq] at this
  show ∑ e, c e * N.load x e ≤ ∑ e, c e * N.load y e
  rw [← path_edge_swap, ← path_edge_swap, Fintype.sum_sigma, Fintype.sum_sigma]
  refine Finset.sum_le_sum fun i _ => ?_
  have hne : (Finset.univ : Finset (N.SPath i)).Nonempty := by
    haveI := hN.2.1 i; exact Finset.univ_nonempty
  set m := Finset.univ.inf' hne (fun p : N.SPath i => (p.1.map c).sum)
  have hm : ∀ p : N.SPath i, m ≤ (p.1.map c).sum := fun p => Finset.inf'_le _ (Finset.mem_univ p)
  have hxm : ∀ p : N.SPath i, (p.1.map c).sum * x ⟨i, p⟩ = m * x ⟨i, p⟩ := by
    intro p
    rcases (hx0 ⟨i, p⟩).lt_or_eq with hp | hp
    · congr 1
      exact le_antisymm (Finset.le_inf' _ _ fun q _ => hw' i p q hp) (hm p)
    · rw [← hp]; ring
  calc ∑ p : N.SPath i, (p.1.map c).sum * x ⟨i, p⟩ = ∑ p : N.SPath i, m * x ⟨i, p⟩ :=
        Finset.sum_congr rfl fun p _ => hxm p
    _ = ∑ p : N.SPath i, m * y ⟨i, p⟩ := by rw [← Finset.mul_sum, ← Finset.mul_sum, hxd, hyd]
    _ ≤ ∑ p : N.SPath i, (p.1.map c).sum * y ⟨i, p⟩ :=
        Finset.sum_le_sum fun p _ => mul_le_mul_of_nonneg_right (hm p) (hy0 _)

theorem loads_unique (hN : N.WellFormed) (t : ℝ) {x y : N.PFlow} (hx : x ∈ N.WEq hN t)
    (hy : y ∈ N.WEq hN t) (e : Fin N.nE) : N.load x e = N.load y e := by
  have hxf : x ∈ (N.toInst hN).feasible := hx.1
  have hyf : y ∈ (N.toInst hN).feasible := hy.1
  have h1 := we_vi hN t hx hyf
  have h2 := we_vi hN t hy hxf
  set f : Fin N.nE → ℝ := fun e => (N.edgeCost e t (N.load x e) - N.edgeCost e t (N.load y e)) *
    (N.load y e - N.load x e) with hf
  have hx0 : ∀ e, 0 ≤ N.load x e := load_nonneg hxf.1
  have hy0 : ∀ e, 0 ≤ N.load y e := load_nonneg hyf.1
  have hneg : ∀ e, N.load x e ≠ N.load y e → f e < 0 := by
    intro e hne
    rcases hne.lt_or_gt with h | h
    · have := edgeCost_strictMono hN t e (hx0 e) h
      exact mul_neg_of_neg_of_pos (by linarith) (by linarith)
    · have := edgeCost_strictMono hN t e (hy0 e) h
      exact mul_neg_of_pos_of_neg (by linarith) (by linarith)
  have hnp : ∀ e, f e ≤ 0 := fun e => by
    by_cases h : N.load x e = N.load y e
    · simp [hf, h]
    · exact (hneg e h).le
  have hsum : 0 ≤ ∑ e, f e := by
    have : ∑ e, f e = (∑ e, N.edgeCost e t (N.load x e) * N.load y e -
        ∑ e, N.edgeCost e t (N.load x e) * N.load x e) +
        (∑ e, N.edgeCost e t (N.load y e) * N.load x e -
        ∑ e, N.edgeCost e t (N.load y e) * N.load y e) := by
      simp only [hf, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [this]; linarith
  have hzero := (Finset.sum_eq_zero_iff_of_nonpos fun e _ => hnp e).1
    (le_antisymm (Finset.sum_nonpos fun e _ => hnp e) hsum) e (Finset.mem_univ e)
  by_contra hne
  exact absurd hzero (hneg e hne).ne

theorem Gx_eq (x : N.PFlow) : N.Gx x = ∑ e, N.ext e * N.load x e := by
  rw [← path_edge_swap]; rfl

end CarbonPricingTraffic.Uniq

open CarbonPricingTraffic in
theorem solution (N : PANetwork) (hN : N.WellFormed) (t : ℝ) (ht : 0 ≤ t)
    (x y : N.PFlow) (hx : x ∈ N.WEq hN t) (hy : y ∈ N.WEq hN t) :
    (∀ e, N.load x e = N.load y e) ∧ N.Gx x = N.Gx y := by
  have h := Uniq.loads_unique hN t hx hy
  refine ⟨h, ?_⟩
  rw [Uniq.Gx_eq, Uniq.Gx_eq]
  exact Finset.sum_congr rfl fun e _ => by rw [h e]
