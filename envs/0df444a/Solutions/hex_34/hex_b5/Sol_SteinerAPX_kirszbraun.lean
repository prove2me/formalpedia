-- Prove2me | solution 1 for SteinerAPX.kirszbraun
-- status  : ACCEPTED   (prove)
-- author  : @jianyq
-- created : 2026-12-14T12:46:49.984162+00:00
-- url     : https://prove2.me/submissions/fb38fa3b-15f3-44a4-92fd-bb1b0ae746ce

import Mathlib

open Set
open scoped InnerProductSpace

section

variable {E F : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

-- Lift (u,v) to (u,v,‖v‖²-‖u‖²). The contraction inequality then becomes
-- an inequality affine in either lifted point with the other held fixed.
private def liftRel (p q : E × F × ℝ) : Prop :=
  p.2.2 + q.2.2 ≤ 2 * ⟪p.2.1, q.2.1⟫_ℝ - 2 * ⟪p.1, q.1⟫_ℝ

private lemma liftRel_symm {p q : E × F × ℝ} (h : liftRel p q) : liftRel q p := by
  unfold liftRel at *
  rw [add_comm, real_inner_comm p.2.1, real_inner_comm p.1]
  exact h

private lemma liftRel_convex (p : E × F × ℝ) : Convex ℝ {q | liftRel p q} := by
  intro x hx y hy a b ha hb hab
  simp only [mem_ofPred_eq, liftRel, Prod.snd_add, Prod.fst_add, Prod.smul_snd,
    Prod.smul_fst, smul_eq_mul, inner_add_right, real_inner_smul_right] at hx hy ⊢
  linarith only [mul_le_mul_of_nonneg_left hx ha, mul_le_mul_of_nonneg_left hy hb,
    congrArg (fun t : ℝ => t * p.2.2) hab]

private lemma lift_bound {s : Set (E × F × ℝ)}
    (h : ∀ p ∈ s, ∀ q ∈ s, liftRel p q) {p : E × F × ℝ} (hp : p ∈ convexHull ℝ s) :
    p.2.2 ≤ ‖p.2.1‖ ^ 2 := by
  have step (x : E × F × ℝ) (hx : ∀ y ∈ s, liftRel x y) : liftRel x p :=
    convexHull_min (s := s) (fun y hy => hx y hy) (liftRel_convex x) hp
  have hpp := step p (fun y hy => liftRel_symm (step y (h y hy)))
  rw [liftRel, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq] at hpp
  linarith only [hpp, sq_nonneg ‖p.1‖]

-- Moving a maximizer a little toward a lifted point would increase the
-- objective if its second component lay outside that point's ball.
private lemma max_ball (z v : F) (c r : ℝ) (hc : c ≤ ‖z‖ ^ 2)
    (hm : ∀ a b : ℝ, 0 ≤ a → 0 ≤ b → a + b = 1 →
      a * c + b * (‖v‖ ^ 2 - r ^ 2) - ‖a • z + b • v‖ ^ 2 ≤ c - ‖z‖ ^ 2) :
    ‖z - v‖ ^ 2 ≤ r ^ 2 := by
  by_contra! h
  have hd := (sq_nonneg r).trans_lt h
  obtain ⟨a, ha, ha'⟩ := exists_between ((div_lt_one hd).mpr h)
  have ha0 := (div_nonneg (sq_nonneg r) hd.le).trans ha.le
  have hb := sub_pos.mpr ha'
  have hmax := hm a (1 - a) ha0 hb.le (by ring)
  have hlt := (div_lt_iff₀ hd).mp ha
  rw [norm_sub_sq_real] at hlt
  rw [norm_add_sq_real, norm_smul, norm_smul, real_inner_smul_left,
    real_inner_smul_right, Real.norm_of_nonneg ha0, Real.norm_of_nonneg hb.le] at hmax
  linarith only [hmax, mul_lt_mul_of_pos_left hlt hb, mul_le_mul_of_nonneg_left hc hb.le]

private lemma finite_balls {I : Type} [Finite I] [Nonempty I] (u : I → E) (v : I → F)
    (h : ∀ i j, ‖v i - v j‖ ≤ ‖u i - u j‖) :
    ∃ z : F, ∀ i, dist z (v i) ≤ ‖u i‖ := by
  let g : I → E × F × ℝ := fun i => (u i, v i, ‖v i‖ ^ 2 - ‖u i‖ ^ 2)
  have hrel : ∀ p ∈ range g, ∀ q ∈ range g, liftRel p q := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    have hij := pow_le_pow_left₀ (norm_nonneg _) (h i j) 2
    rw [norm_sub_sq_real, norm_sub_sq_real] at hij
    simp only [liftRel, g]
    linarith only [hij]
  let obj : E × F × ℝ → ℝ := fun p => p.2.2 - ‖p.2.1‖ ^ 2
  have hcont : Continuous obj := by unfold obj; fun_prop
  obtain ⟨p, hp, hmax⟩ := ((finite_range g).isCompact_convexHull ℝ).exists_isMaxOn
    ((range_nonempty g).mono (subset_convexHull ℝ _)) hcont.continuousOn
  refine ⟨p.2.1, fun i => ?_⟩
  rw [dist_eq_norm]
  refine le_of_sq_le_sq (max_ball _ _ _ _ (lift_bound hrel hp) ?_) (norm_nonneg _)
  intro a b ha hb hab
  exact hmax ((convex_convexHull ℝ (range g)) hp
    (subset_convexHull ℝ _ (mem_range_self i)) ha hb hab)

variable [ProperSpace F]

private lemma all_balls {I : Type} (u : I → E) (v : I → F)
    (h : ∀ i j, ‖v i - v j‖ ≤ ‖u i - u j‖) :
    ∃ z : F, ∀ i, dist z (v i) ≤ ‖u i‖ := by
  classical
  cases isEmpty_or_nonempty I with
  | inl he => exact ⟨0, fun i => isEmptyElim i⟩
  | inr hn =>
    obtain ⟨i₀⟩ := hn
    let B := fun i => Metric.closedBall (v i) ‖u i‖
    have hcompact : IsCompact (B i₀) := isCompact_closedBall _ _
    have hfip : ∀ s : Finset I, (B i₀ ∩ ⋂ i ∈ s, B i).Nonempty := by
      intro s
      let t := insert i₀ s
      have hi₀ : i₀ ∈ t := Finset.mem_insert_self _ _
      let : Nonempty ↥t := ⟨⟨i₀, hi₀⟩⟩
      obtain ⟨z, hz⟩ := finite_balls (fun i : t => u i) (fun i : t => v i)
        (fun i j => h i j)
      exact ⟨z, hz ⟨i₀, hi₀⟩, mem_iInter₂.mpr fun i hi =>
        hz ⟨i, Finset.mem_insert_of_mem hi⟩⟩
    obtain ⟨z, _, hz⟩ := hcompact.inter_iInter_nonempty B (fun _ => Metric.isClosed_closedBall) hfip
    exact ⟨z, fun i => mem_iInter.mp hz i⟩

-- Partial graphs are ordered by inclusion; the metric bound ensures uniqueness.
private lemma maximal_graph (A : Set E) (f : E → F) (K : NNReal) (hf : LipschitzOnWith K f A) :
    ∃ F' : E → F, LipschitzWith K F' ∧ EqOn F' f A := by
  let S : Set (Set (E × F)) := {G | ∀ p ∈ G, ∀ q ∈ G, dist p.2 q.2 ≤ (K : ℝ) * dist p.1 q.1}
  have hc : ∀ c ⊆ S, IsChain (· ⊆ ·) c → c.Nonempty → ∃ G ∈ S, ∀ s ∈ c, s ⊆ G := by
    intro c hsub hchain _
    refine ⟨⋃₀ c, ?_, fun _ => subset_sUnion_of_mem⟩
    rintro p ⟨s, hs, hps⟩ q ⟨t, ht, hqt⟩
    obtain ⟨r, hr, hsr, htr⟩ := hchain.directedOn s hs t ht
    exact hsub hr p (hsr hps) q (htr hqt)
  have hA : (fun x => (x, f x)) '' A ∈ S := by
    rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
    exact hf.dist_le_mul x hx y hy
  obtain ⟨G, hG, hmem, hmax⟩ := zorn_subset_nonempty S hc _ hA
  have htotal (x : E) : ∃ z : F, (x, z) ∈ G := by
    let u : G → E := fun p => (K : ℝ) • (p.val.1 - x)
    let v : G → F := fun p => p.val.2
    have huv : ∀ p q, ‖v p - v q‖ ≤ ‖u p - u q‖ := by
      intro p q
      simpa only [u, v, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg, dist_eq_norm] using
        hmem p.val p.property q.val q.property
    obtain ⟨z, hz⟩ := all_balls u v huv
    have hnew (p : E × F) (hp : p ∈ G) : dist z p.2 ≤ (K : ℝ) * dist x p.1 := by
      rw [dist_comm x, dist_eq_norm p.1]
      simpa only [u, v, norm_smul, Real.norm_eq_abs, abs_of_nonneg K.coe_nonneg] using hz ⟨p, hp⟩
    have hplus : insert (x, z) G ∈ S := by
      rintro p (rfl | hp) q (rfl | hq)
      · simp
      · exact hnew q hq
      · rw [dist_comm, dist_comm p.1]
        exact hnew p hp
      · exact hmem p hp q hq
    exact ⟨z, hmax hplus (subset_insert _ _) (mem_insert _ _)⟩
  choose F' hF using htotal
  refine ⟨F', LipschitzWith.of_dist_le_mul (fun x y => hmem _ (hF x) _ (hF y)), ?_⟩
  intro x hx
  have h := hmem _ (hF x) (x, f x) (hG ⟨x, hx, rfl⟩)
  simpa using h

end

theorem solution {ι ι' : Type} [Fintype ι] [Fintype ι'] (A : Set (EuclideanSpace ℝ ι))
    (f : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι') (K : NNReal) (hf : LipschitzOnWith K f A) :
    ∃ F : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι', LipschitzWith K F ∧ Set.EqOn F f A := by
  exact maximal_graph A f K hf
