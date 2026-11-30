-- Prove2me | solution 1 for SplitDeliveryVRPTW.Known.exists_merge_repeated_visit
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T18:17:40.059025+00:00
-- url     : https://prove2.me/submissions/c8ab859e-0aed-4a25-a0f1-9ba6cfa74a23

import Mathlib
import Definitions.hex_49.hex_43.Def_SplitDeliveryVRPTW_Known_Instance
import Definitions.hex_9f.hex_e2.Def_SplitDeliveryVRPTW_Known_Solution
import Theorems.hex_55.hex_40.Thm_SplitDeliveryVRPTW_Known_exists_route_drop_zero_visit

namespace SplitDeliveryVRPTW.Known

variable {n : ℕ} {I : Instance n}

theorem sum_two_change (s : Finset ℕ) (a b : ℕ) (ha : a ∈ s) (hb : b ∈ s) (hab : a ≠ b)
    (F G : ℕ → ℝ) (hrest : ∀ k, k ≠ a → k ≠ b → F k = G k) :
    ∑ k ∈ s, F k = ∑ k ∈ s, G k + (F a - G a) + (F b - G b) := by
  have h : ∑ k ∈ s, (F k - G k) = (F a - G a) + (F b - G b) :=
    Finset.sum_eq_add_of_mem a b ha hb hab (fun c _ hc => by rw [hrest c hc.1 hc.2, sub_self])
  rw [Finset.sum_sub_distrib] at h
  linarith

/-- Move the whole quantity of visit `b` to visit `a` of the same customer. -/
theorem Route.exists_moveQty (r : Route I) (a b : ℕ) (ha : a < r.visits.length)
    (hb : b < r.visits.length) (hab : a ≠ b) (hsame : r.visits[a] = r.visits[b]) :
    ∃ r' : Route I, r'.visits = r.visits ∧ r'.qty b = 0 ∧ (∀ k, k ≠ a → k ≠ b → r'.qty k = r.qty k) ∧
      (∀ i, r'.delivered i = r.delivered i) ∧ r'.cost = r.cost := by
  let q : ℕ → ℝ := fun k => if k = b then 0 else if k = a then r.qty a + r.qty b else r.qty k
  have hqa : q a = r.qty a + r.qty b := by simp [q, hab]
  have hqb : q b = 0 := by simp [q]
  have hrest : ∀ k, k ≠ a → k ≠ b → q k = r.qty k := fun k h1 h2 => by simp [q, h1, h2]
  have hma : a ∈ Finset.range r.visits.length := Finset.mem_range.2 ha
  have hmb : b ∈ Finset.range r.visits.length := Finset.mem_range.2 hb
  refine ⟨Route.mk r.visits q r.time r.arcs_ok r.window_ok r.travel_ok ?_ ?_, rfl, hqb, hrest, ?_, rfl⟩
  · intro k hk
    by_cases h1 : k = b
    · rw [h1, hqb]
    · by_cases h2 : k = a
      · rw [h2, hqa]; have := r.qty_nonneg a ha; have := r.qty_nonneg b hb; linarith
      · rw [hrest k h2 h1]; exact r.qty_nonneg k hk
  · rw [sum_two_change _ a b hma hmb hab q r.qty hrest, hqa, hqb]
    have := r.capacity_ok
    linarith
  · intro i
    show ∑ k ∈ Finset.range r.visits.length, (if r.visits[k]? = some i then q k else 0) =
      ∑ k ∈ Finset.range r.visits.length, (if r.visits[k]? = some i then r.qty k else 0)
    rw [sum_two_change _ a b hma hmb hab _ (fun k => if r.visits[k]? = some i then r.qty k else 0)
      (fun k h1 h2 => by simp only [hrest k h1 h2])]
    simp only [hqa, hqb, List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb, hsame]
    split_ifs <;> ring

theorem sum_update_one {m : ℕ} (F : Fin m → Route I) (a : Fin m) (ra : Route I)
    (g : Route I → ℝ) :
    ∑ x, g (Function.update F a ra x) = ∑ x, g (F x) + (g ra - g (F a)) := by
  have h : ∑ x, (g (Function.update F a ra x) - g (F x)) = g ra - g (F a) := by
    rw [Fintype.sum_eq_single a (fun x hx => by rw [Function.update_of_ne hx, sub_self])]
    simp
  rw [Finset.sum_sub_distrib] at h
  linarith

/-- replacing one route by a route delivering the same amounts with no larger cost and
fewer visits -/
theorem Solution.exists_replace_one (S : Solution I) (hS : S.Feasible) (a : Fin S.m)
    (ra : Route I) (hd : ∀ i, ra.delivered i = (S.routes a).delivered i)
    (hc : ra.cost ≤ (S.routes a).cost)
    (hl : ra.visits.length < (S.routes a).visits.length) :
    ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧ (∑ f, (S'.routes f).visits.length) < (∑ f, (S.routes f).visits.length) := by
  refine ⟨⟨S.m, Function.update S.routes a ra⟩, ?_, ?_, ?_⟩
  · intro i
    have := hS i
    have e := sum_update_one S.routes a ra (fun r : Route I => r.delivered i)
    beta_reduce at e
    show I.d i ≤ ∑ x, (Function.update S.routes a ra x).delivered i
    rw [e, hd]; simpa using this
  · have e := sum_update_one S.routes a ra (fun r : Route I => r.cost)
    beta_reduce at e
    show ∑ x, (Function.update S.routes a ra x).cost ≤ S.cost
    rw [e]; unfold Solution.cost; linarith
  · have : ((∑ f, (Function.update S.routes a ra f).visits.length : ℕ) : ℝ) <
        ((∑ f, (S.routes f).visits.length : ℕ) : ℝ) := by
      push_cast
      rw [sum_update_one S.routes a ra (fun r => (r.visits.length : ℝ))]
      have : (ra.visits.length : ℝ) < (S.routes a).visits.length := by exact_mod_cast hl
      linarith
    exact_mod_cast this

/-- Remark 1 move: a route visiting a customer twice can be shortened. -/
theorem exists_merge_repeated_visit (hTri : I.TriangleInequality) (S : Solution I)
    (hS : S.Feasible) (a : Fin S.m) (ha : ¬ (S.routes a).visits.Nodup) :
    ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧ (∑ f, (S'.routes f).visits.length) < (∑ f, (S.routes f).visits.length) := by
  set r := S.routes a with hr
  rw [List.nodup_iff_injective_getElem] at ha
  simp only [Function.Injective, not_forall] at ha
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩, hxy, hne⟩ := ha
  have hne' : x ≠ y := fun h => hne (Fin.ext h)
  obtain ⟨r1, hv1, hq1, -, hd1, hc1⟩ := r.exists_moveQty x y hx hy hne' hxy
  obtain ⟨r2, hl2, hd2, hc2, -⟩ := exists_route_drop_zero_visit hTri r1 y (by rw [hv1]; exact hy) hq1
  exact S.exists_replace_one hS a r2 (fun i => by rw [hd2, hd1]) (by linarith)
    (by rw [hv1] at hl2; exact hl2)

end SplitDeliveryVRPTW.Known

open SplitDeliveryVRPTW.Known

theorem solution {n : ℕ} {I : Instance n} (hTri : I.TriangleInequality)
    (S : Solution I) (hS : S.Feasible) (a : Fin S.m) (ha : ¬ (S.routes a).visits.Nodup) :
    ∃ S' : Solution I, S'.Feasible ∧ S'.cost ≤ S.cost ∧
      (∑ f, (S'.routes f).visits.length) < (∑ f, (S.routes f).visits.length) :=
  exists_merge_repeated_visit hTri S hS a ha
