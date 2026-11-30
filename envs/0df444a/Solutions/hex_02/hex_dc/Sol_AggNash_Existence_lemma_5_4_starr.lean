-- Prove2me | solution 1 for AggNash.Existence.lemma_5_4_starr
-- status  : ACCEPTED   (prove)
-- author  : @martelus trismortuus
-- created : 2026-11-30T08:26:17.801226+00:00
-- url     : https://prove2.me/submissions/9c2e5c9e-9d61-4d5f-b4ed-4c229e1cd207

import Mathlib
import Mathlib.Tactic
set_option maxHeartbeats 1000000

section
open scoped Pointwise
end

open scoped Pointwise
namespace AggNash.Existence

/-- Lemma 5.4, second bullet (p. 17). For compact sets `S₁, …, S_m ⊂ ℝ^q` and
`x ∈ conv ∑ᵢ Sᵢ`, there are `yᵢ ∈ Sᵢ` with `‖x − ∑ᵢ yᵢ‖ ≤ √(min{q, m}) · D`, where `D` bounds
the diameter of every `Sᵢ` (for instance the maximal diameter). -/
theorem _root_.solution (q m : ℕ) (S : Fin m → Set (EuclideanSpace ℝ (Fin q)))
    (hS : ∀ i, IsCompact (S i)) (x : EuclideanSpace ℝ (Fin q))
    (hx : x ∈ convexHull ℝ (∑ i, S i)) (D : ℝ) (hD : ∀ i, Metric.diam (S i) ≤ D) :
    ∃ y : Fin m → EuclideanSpace ℝ (Fin q), (∀ i, y i ∈ S i) ∧
      ‖x - ∑ i, y i‖ ≤ Real.sqrt (min q m : ℕ) * D  := by
  classical
  have D0 : 0 ≤ D ∨ m = 0 := by
    rcases Nat.eq_zero_or_pos m with h | h
    · exact Or.inr h
    · exact Or.inl (le_trans Metric.diam_nonneg (hD ⟨0, h⟩))
  have hxsum : x ∈ ∑ i, convexHull ℝ (S i) := by
    rw [← convexHull_sum]; exact hx
  obtain ⟨z0, hz0, hz0s⟩ := (Set.mem_fintype_sum _ _).1 hxsum
  have ne : ∀ i, (S i).Nonempty := fun i => convexHull_nonempty_iff.1 ⟨_, hz0 i⟩
  -- decomposition with at most q fractional indices
  obtain ⟨z, F, hzconv, hzS, hzsum, hFcard⟩ : ∃ (z : Fin m → EuclideanSpace ℝ (Fin q)) (F : Finset (Fin m)),
      (∀ i, z i ∈ convexHull ℝ (S i)) ∧ (∀ i ∉ F, z i ∈ S i) ∧ ∑ i, z i = x ∧ F.card ≤ min q m := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      refine ⟨z0, ∅, hz0, fun i => i.elim0, hz0s, by simp⟩
    have mR : (0:ℝ) < m := by exact_mod_cast hm
    set T : Set (EuclideanSpace ℝ (Fin q) × (Fin m → ℝ)) := {w | ∃ i, w.1 ∈ S i ∧ w.2 = Pi.single i 1} with hT
    set target : EuclideanSpace ℝ (Fin q) × (Fin m → ℝ) := ((m:ℝ)⁻¹ • x, fun _ => (m:ℝ)⁻¹) with htar
    have mem : target ∈ convexHull ℝ T := by
      have piece : ∀ i, (z0 i, (Pi.single i 1 : Fin m → ℝ)) ∈ convexHull ℝ T := by
        intro i
        have sub : (fun s : EuclideanSpace ℝ (Fin q) => (s, (Pi.single i 1 : Fin m → ℝ))) '' convexHull ℝ (S i) ⊆ convexHull ℝ T := by
          have e : (fun s : EuclideanSpace ℝ (Fin q) => (s, (Pi.single i 1 : Fin m → ℝ)))
              = ⇑((AffineMap.id ℝ (EuclideanSpace ℝ (Fin q))).prod (AffineMap.const ℝ (EuclideanSpace ℝ (Fin q)) (Pi.single i 1 : Fin m → ℝ))) := by
            funext s; rfl
          rw [e, AffineMap.image_convexHull]
          refine convexHull_mono ?_
          rintro w ⟨s, hs, rfl⟩
          exact ⟨i, hs, rfl⟩
        exact sub ⟨z0 i, hz0 i, rfl⟩
      have comb := (convex_convexHull ℝ T).sum_mem (t := Finset.univ) (w := fun _ : Fin m => (m:ℝ)⁻¹)
        (z := fun i => (z0 i, (Pi.single i 1 : Fin m → ℝ))) (fun _ _ => inv_nonneg.2 mR.le)
        (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_inv_cancel₀ mR.ne'])
        (fun i _ => piece i)
      have e : (∑ i : Fin m, (m:ℝ)⁻¹ • (z0 i, (Pi.single i 1 : Fin m → ℝ))) = target := by
        refine Prod.ext ?_ ?_
        · rw [Prod.fst_sum]
          show ∑ i, (m:ℝ)⁻¹ • z0 i = (m:ℝ)⁻¹ • x
          rw [← Finset.smul_sum, hz0s]
        · rw [Prod.snd_sum]
          show ∑ i : Fin m, (m:ℝ)⁻¹ • (Pi.single i 1 : Fin m → ℝ) = fun _ => (m:ℝ)⁻¹
          funext j
          rw [Finset.sum_apply]
          simp [Pi.single_apply]
      rwa [e] at comb
    obtain ⟨ι, hι, p, w, hpT, hind, hw0, hw1, hwsum⟩ := eq_pos_convex_span_of_mem_convexHull mem
    have pdata : ∀ k, ∃ i, (p k).1 ∈ S i ∧ (p k).2 = Pi.single i 1 := fun k => hpT ⟨k, rfl⟩
    choose idx hidx using pdata
    have lin : LinearIndependent ℝ p := by
      rw [Fintype.linearIndependent_iff]
      intro g hg k
      have s0 : ∑ k, g k = 0 := by
        have h := congrArg (fun v : EuclideanSpace ℝ (Fin q) × (Fin m → ℝ) => ∑ j, v.2 j) hg
        simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.snd_zero,
          Pi.zero_apply, Finset.sum_const_zero] at h
        rw [Finset.sum_comm] at h
        have one : ∀ k, ∑ j, g k * (p k).2 j = g k := by
          intro k
          rw [← Finset.mul_sum, (hidx k).2]
          simp [Pi.single_apply]
        simpa only [one] using h
      have wsum : Finset.univ.weightedVSub p g = (0 : EuclideanSpace ℝ (Fin q) × (Fin m → ℝ)) := by
        rw [Finset.weightedVSub_eq_linear_combination _ s0]
        exact hg
      exact (affineIndependent_iff.1 hind) Finset.univ g s0 hg k (Finset.mem_univ k)
    have cardι : Fintype.card ι ≤ q + m := by
      have := lin.fintype_card_le_finrank
      rwa [Module.finrank_prod, finrank_euclideanSpace_fin, Module.finrank_fin_fun] at this
    have snd : ∀ j : Fin m, ∑ k ∈ Finset.univ.filter (fun k => idx k = j), w k = (m:ℝ)⁻¹ := by
      intro j
      have h := congrArg (fun v : EuclideanSpace ℝ (Fin q) × (Fin m → ℝ) => v.2 j) hwsum
      simp only [Prod.snd_sum, Prod.smul_snd, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, htar] at h
      rw [← h, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [(hidx k).2, Pi.single_apply]
      by_cases e : idx k = j
      · rw [if_pos e, if_pos e.symm, mul_one]
      · rw [if_neg e, if_neg (Ne.symm e), mul_zero]
    set z : Fin m → EuclideanSpace ℝ (Fin q) := fun j => (m:ℝ) • ∑ k ∈ Finset.univ.filter (fun k => idx k = j), w k • (p k).1 with hz
    set F : Finset (Fin m) := Finset.univ.filter (fun j => 2 ≤ (Finset.univ.filter (fun k => idx k = j)).card) with hF
    have zconv : ∀ j, z j ∈ convexHull ℝ (S j) := by
      intro j
      have e : z j = ∑ k ∈ Finset.univ.filter (fun k => idx k = j), ((m:ℝ) * w k) • (p k).1 := by
        show (m:ℝ) • _ = _
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl (fun k _ => smul_smul _ _ _)
      rw [e]
      refine (convex_convexHull ℝ (S j)).sum_mem (fun k _ => mul_nonneg mR.le (hw0 k).le) ?_ (fun k hk => ?_)
      · rw [← Finset.mul_sum, snd, mul_inv_cancel₀ mR.ne']
      · have h := (hidx k).1
        rw [(Finset.mem_filter.1 hk).2] at h
        exact subset_convexHull ℝ _ h
    have each : ∀ j, 1 ≤ (Finset.univ.filter (fun k => idx k = j)).card := by
      intro j
      rw [Nat.one_le_iff_ne_zero, Ne, Finset.card_eq_zero]
      intro e
      have h := snd j
      rw [e, Finset.sum_empty] at h
      exact (inv_pos.2 mR).ne h
    refine ⟨z, F, zconv, fun j hj => ?_, ?_, ?_⟩
    · have c1 : (Finset.univ.filter (fun k => idx k = j)).card = 1 := by
        have h2 : ¬ 2 ≤ (Finset.univ.filter (fun k => idx k = j)).card := fun h => hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
        have := each j
        omega
      obtain ⟨k, hk⟩ := Finset.card_eq_one.1 c1
      have wk : w k = (m:ℝ)⁻¹ := by
        have h := snd j
        rwa [hk, Finset.sum_singleton] at h
      have e : z j = (p k).1 := by
        show (m:ℝ) • _ = _
        rw [hk, Finset.sum_singleton, wk, smul_smul, mul_inv_cancel₀ mR.ne', one_smul]
      rw [e]
      have h := (hidx k).1
      have : idx k = j := by
        have : k ∈ Finset.univ.filter (fun k => idx k = j) := by rw [hk]; exact Finset.mem_singleton_self k
        exact (Finset.mem_filter.1 this).2
      rwa [this] at h
    · show ∑ j, (m:ℝ) • _ = x
      rw [← Finset.smul_sum, Finset.sum_fiberwise Finset.univ idx (fun k => w k • (p k).1)]
      have h := congrArg Prod.fst hwsum
      rw [Prod.fst_sum] at h
      simp only [Prod.smul_fst, htar] at h
      rw [h, smul_smul, mul_inv_cancel₀ mR.ne', one_smul]
    · have tot : ∑ j, (Finset.univ.filter (fun k => idx k = j)).card = Fintype.card ι := by
        rw [← Finset.card_univ]
        exact (Finset.card_eq_sum_card_fiberwise (fun k _ => Finset.mem_univ (idx k))).symm
      have lb : ∑ j : Fin m, (1 + if j ∈ F then 1 else 0) ≤ ∑ j, (Finset.univ.filter (fun k => idx k = j)).card := by
        refine Finset.sum_le_sum (fun j _ => ?_)
        split_ifs with h
        · exact (Finset.mem_filter.1 h).2
        · exact each j
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul, mul_one,
        Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, smul_eq_mul, mul_one, tot] at lb
      refine le_min (by omega) ?_
      exact (Finset.card_le_univ F).trans (by rw [Fintype.card_fin])
  -- rounding
  have step : ∀ (i : Fin m) (e : EuclideanSpace ℝ (Fin q)), ∃ s ∈ S i, ‖e + (z i - s)‖ ^ 2 ≤ ‖e‖ ^ 2 + D ^ 2 := by
    intro i e
    obtain ⟨ι, hfi, w, p, hw0, hw1, hp, hpe⟩ := mem_convexHull_iff_exists_fintype.1 (hzconv i)
    by_contra hc
    push Not at hc
    have dist2 : ∀ a b, ‖p a - p b‖ ^ 2 ≤ D ^ 2 := by
      intro a b
      have h : ‖p a - p b‖ ≤ D := by
        rw [← dist_eq_norm]
        exact (Metric.dist_le_diam_of_mem (hS i).isBounded (hp a) (hp b)).trans (hD i)
      exact pow_le_pow_left₀ (norm_nonneg _) h 2
    have center : ∑ a, w a • (z i - p a) = 0 := by
      simp only [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hw1, one_smul, hpe, sub_self]
    have exp : ∑ a, w a * ‖e + (z i - p a)‖ ^ 2 = ‖e‖ ^ 2 + ∑ a, w a * ‖z i - p a‖ ^ 2 := by
      have : ∀ a, w a * ‖e + (z i - p a)‖ ^ 2 = w a * ‖e‖ ^ 2 + 2 * inner ℝ e (w a • (z i - p a)) + w a * ‖z i - p a‖ ^ 2 := by
        intro a
        rw [norm_add_sq_real, real_inner_smul_right]; ring
      rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.sum_mul, hw1,
        one_mul, ← Finset.mul_sum, ← inner_sum, center, inner_zero_right, mul_zero, add_zero]
    have var : ∑ a, w a * ‖z i - p a‖ ^ 2 ≤ D ^ 2 := by
      have e1 : ∀ b, ∑ a, w a * ‖p a - p b‖ ^ 2 = ‖z i - p b‖ ^ 2 + ∑ a, w a * ‖z i - p a‖ ^ 2 := by
        intro b
        have : ∀ a, w a * ‖p a - p b‖ ^ 2 = w a * ‖z i - p b‖ ^ 2 - 2 * inner ℝ (z i - p b) (w a • (z i - p a)) + w a * ‖z i - p a‖ ^ 2 := by
          intro a
          have h : p a - p b = (z i - p b) - (z i - p a) := by abel
          rw [h, norm_sub_sq_real, real_inner_smul_right]; ring
        rw [Finset.sum_congr rfl (fun a _ => this a), Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, hw1,
          one_mul, ← Finset.mul_sum, ← inner_sum, center, inner_zero_right, mul_zero, sub_zero]
      have dbl : ∑ b, w b * (∑ a, w a * ‖p a - p b‖ ^ 2) = 2 * ∑ a, w a * ‖z i - p a‖ ^ 2 := by
        simp only [e1, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul, hw1, one_mul]
        ring
      have ub : ∑ b, w b * (∑ a, w a * ‖p a - p b‖ ^ 2) ≤ D ^ 2 := by
        have : ∀ b, w b * (∑ a, w a * ‖p a - p b‖ ^ 2) ≤ w b * D ^ 2 := by
          intro b
          refine mul_le_mul_of_nonneg_left ?_ (hw0 b)
          refine (Finset.sum_le_sum (fun a _ => mul_le_mul_of_nonneg_left (dist2 a b) (hw0 a))).trans (le_of_eq ?_)
          rw [← Finset.sum_mul, hw1, one_mul]
        refine (Finset.sum_le_sum (fun b _ => this b)).trans (le_of_eq ?_)
        rw [← Finset.sum_mul, hw1, one_mul]
      have nn : 0 ≤ ∑ a, w a * ‖z i - p a‖ ^ 2 := Finset.sum_nonneg (fun a _ => mul_nonneg (hw0 a) (sq_nonneg _))
      linarith
    have gt : ‖e‖ ^ 2 + D ^ 2 < ∑ a, w a * ‖e + (z i - p a)‖ ^ 2 := by
      obtain ⟨a0, ha0⟩ : ∃ a, 0 < w a := by
        by_contra h
        push Not at h
        have : ∑ a, w a ≤ 0 := Finset.sum_nonpos (fun a _ => h a)
        linarith
      have h : ∑ a, w a * (‖e‖ ^ 2 + D ^ 2) < ∑ a, w a * ‖e + (z i - p a)‖ ^ 2 :=
        Finset.sum_lt_sum (fun a _ => mul_le_mul_of_nonneg_left (hc (p a) (hp a)).le (hw0 a))
          ⟨a0, Finset.mem_univ _, mul_lt_mul_of_pos_left (hc (p a0) (hp a0)) ha0⟩
      rwa [← Finset.sum_mul, hw1, one_mul] at h
    rw [exp] at gt
    linarith
  have round : ∀ G : Finset (Fin m), ∃ y : Fin m → EuclideanSpace ℝ (Fin q), (∀ i ∈ G, y i ∈ S i)
      ∧ ‖∑ i ∈ G, (z i - y i)‖ ^ 2 ≤ G.card * D ^ 2 := by
    intro G
    induction G using Finset.induction_on with
    | empty => exact ⟨z, fun i h => by simp at h, by simp⟩
    | insert a G ha ih =>
      obtain ⟨y, hy, hb⟩ := ih
      obtain ⟨s, hs, hsb⟩ := step a (∑ i ∈ G, (z i - y i))
      refine ⟨Function.update y a s, fun i hi => ?_, ?_⟩
      · rcases Finset.mem_insert.1 hi with h | h
        · subst h; rwa [Function.update_self]
        · rw [Function.update_of_ne (fun e => ha (by rwa [e] at h))]; exact hy i h
      · have same : ∑ i ∈ G, (z i - Function.update y a s i) = ∑ i ∈ G, (z i - y i) :=
          Finset.sum_congr rfl (fun i hi => by rw [Function.update_of_ne (fun e => ha (by rwa [e] at hi))])
        rw [Finset.sum_insert ha, Function.update_self, same, add_comm, Finset.card_insert_of_notMem ha]
        push_cast
        linarith
  obtain ⟨y, hy, hb⟩ := round F
  set y' : Fin m → EuclideanSpace ℝ (Fin q) := fun i => if i ∈ F then y i else z i with hy'
  refine ⟨y', fun i => ?_, ?_⟩
  · simp only [hy']
    split_ifs with h
    · exact hy i h
    · exact hzS i h
  have diff : x - ∑ i, y' i = ∑ i ∈ F, (z i - y i) := by
    rw [← hzsum, ← Finset.sum_sub_distrib]
    have : ∀ i, z i - y' i = if i ∈ F then z i - y i else 0 := by
      intro i
      simp only [hy']
      split_ifs
      · rfl
      · exact sub_self _
    rw [Finset.sum_congr rfl (fun i _ => this i), Finset.sum_ite_mem, Finset.univ_inter]
  rw [diff]
  rcases D0 with D0 | hm
  swap
  · subst hm
    have : F = ∅ := Finset.eq_empty_of_forall_notMem (fun i _ => i.elim0)
    rw [this]; simp
  have rhs : Real.sqrt (min q m : ℕ) * D = Real.sqrt ((min q m : ℕ) * D ^ 2) := by
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq D0]
  rw [rhs]
  refine Real.le_sqrt_of_sq_le (hb.trans ?_)
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hFcard) (sq_nonneg _)


end AggNash.Existence

