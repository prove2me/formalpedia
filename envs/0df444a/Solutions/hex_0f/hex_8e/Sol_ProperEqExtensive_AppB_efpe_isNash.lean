-- Prove2me | solution 1 for ProperEqExtensive.AppB.efpe_isNash
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-19T00:14:32.076601+00:00
-- url     : https://prove2.me/submissions/117b2be8-8448-4255-aa13-27009192c50b

import Mathlib
import Definitions.hex_e5.hex_13.Def_ProperEqExtensive_EFPE

section
open Classical

namespace ProperEqExtensive
namespace EP

variable (T : TFDP)

theorem ep_mem_acts {j : Fin T.k} {σ : Fin T.m} : σ ∈ T.acts j ↔ T.dec σ = some j := by
  simp [TFDP.acts]

theorem ep_anc_depth_le {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (T.depth_lt _ j hj).le

theorem ep_anc_child {c σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    T.Anc c σ ↔ c = σ ∨ T.Anc c (T.parent j) := by
  constructor
  · intro hc
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 hc with h1 | ⟨d, hd, j', hj', rfl⟩
    · exact Or.inl h1.symm
    · rw [h] at hj'
      cases hj'
      exact Or.inr hd
  · rintro (rfl | hc)
    · exact Relation.ReflTransGen.refl
    · exact Relation.ReflTransGen.tail hc ⟨j, h, rfl⟩

theorem ep_anc_root' {c : Fin T.m} (h : T.Anc c T.root) : c = T.root := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, _, j', hj', _⟩
  · exact h1.symm
  · have := (T.dec_eq_none_iff T.root).2 rfl
    rw [this] at hj'
    cases hj'

theorem ep_anc_lt {a b : Fin T.m} (h : T.Anc a b) (hne : a ≠ b) : T.depth a < T.depth b := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact (ep_anc_depth_le T hd).trans_lt (T.depth_lt _ j' hj')

theorem ep_anc_total {a b τ : Fin T.m} (h1 : T.Anc a τ) (h2 : T.Anc b τ) :
    T.Anc a b ∨ T.Anc b a := by
  revert h2
  induction h1 with
  | refl => intro h2; exact Or.inr h2
  | @tail c d hac hcd ih =>
    intro h2
    rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h2 with h3 | ⟨e, he, j', hj', rfl⟩
    · subst h3
      exact Or.inl (Relation.ReflTransGen.tail hac hcd)
    · obtain ⟨j, hj, rfl⟩ := hcd
      rw [hj] at hj'
      cases hj'
      exact ih he

theorem ep_not_anc_parent {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    ¬ T.Anc b (T.parent j) := by
  intro h
  have := ep_anc_depth_le T h
  have := T.depth_lt b j ((ep_mem_acts T).1 hb)
  omega

theorem ep_act_unique {j : Fin T.k} {a b τ : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (h1 : T.Anc a τ) (h2 : T.Anc b τ) : a = b := by
  have key : ∀ a b, a ∈ T.acts j → b ∈ T.acts j → T.Anc a b → a = b := by
    intro a b ha hb h
    rcases (ep_anc_child T ((ep_mem_acts T).1 hb)).1 h with h | h
    · exact h
    · exact absurd h (ep_not_anc_parent T ha)
  rcases ep_anc_total T h1 h2 with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm

theorem ep_anc_root (τ : Fin T.m) : T.Anc T.root τ := by
  match h : T.dec τ with
  | none =>
    rw [(T.dec_eq_none_iff τ).1 h]
    exact Relation.ReflTransGen.refl
  | some j => exact Relation.ReflTransGen.tail (ep_anc_root (T.parent j)) ⟨j, h, rfl⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem ep_depth_root_lt {τ : Fin T.m} (h : τ ≠ T.root) : T.depth T.root < T.depth τ :=
  ep_anc_lt T (ep_anc_root T τ) (Ne.symm h)

theorem ep_le_parent {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : x τ ≤ x (T.parent j) := by
  rw [hx.2.1 j]
  exact Finset.single_le_sum (fun i _ => hx.2.2 i) ((ep_mem_acts T).2 h)

theorem ep_le_anc {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {b τ : Fin T.m} (h : T.Anc b τ) :
    x τ ≤ x b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (ep_le_parent T hx hj).trans ih

theorem ep_le_one {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (τ : Fin T.m) : x τ ≤ 1 := by
  have := ep_le_anc T hx (ep_anc_root T τ)
  rwa [hx.1] at this


theorem ep_sum_dec (g : Fin T.k → Fin T.m → ℝ) :
    ∑ a, (match T.dec a with | none => 0 | some j => g j a) = ∑ j, ∑ a ∈ T.acts j, g j a := by
  rw [← Finset.sum_fiberwise Finset.univ T.dec, Fintype.sum_option]
  have h0 : ∑ a ∈ Finset.univ.filter (fun a => T.dec a = none),
      (match T.dec a with | none => 0 | some j => g j a) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    rw [(Finset.mem_filter.1 ha).2]
  rw [h0, zero_add]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  have hs : Finset.univ.filter (fun a => T.dec a = some j) = T.acts j := by
    ext a; simp [TFDP.acts]
  rw [hs]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [(ep_mem_acts T).1 ha]

/-- generalized performance-difference identity -/
theorem ep_ip_eq (u W : Fin T.m → ℝ) (V : Fin T.k → ℝ)
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), V j)
    {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x = W T.root - ∑ τ, x τ * (match T.dec τ with | none => 0 | some j => V j - W τ) := by
  have hsplit : ip u x = ∑ a, W a * x a - ∑ j, V j * x (T.parent j) := by
    unfold ip
    have e : ∀ τ, u τ * x τ = W τ * x τ -
        (∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), V j) * x τ := by
      intro τ
      have := hbell τ
      rw [show u τ = W τ - ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), V j by linarith]
      ring
    rw [Finset.sum_congr rfl (fun τ _ => e τ), Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ T.parent (fun j => V j * x (T.parent j))]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(Finset.mem_filter.1 hj).2]
  have hflow : ∑ j, V j * x (T.parent j) =
      ∑ a, (match T.dec a with | none => 0 | some j => V j * x a) := by
    rw [ep_sum_dec T (fun j a => V j * x a)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hx.2.1 j, Finset.mul_sum]
  rw [hsplit, hflow, ← Finset.sum_sub_distrib]
  have hpt : ∀ a, W a * x a - (match T.dec a with | none => 0 | some j => V j * x a) =
      (if a = T.root then W T.root else 0) -
        x a * (match T.dec a with | none => 0 | some j => V j - W a) := by
    intro a
    match h : T.dec a with
    | none =>
      have ha := (T.dec_eq_none_iff a).1 h
      subst ha
      rw [if_pos rfl, hx.1]; ring
    | some j =>
      have ha : a ≠ T.root := fun e => by rw [(T.dec_eq_none_iff a).2 e] at h; cases h
      rw [if_neg ha]; ring
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem ep_child_unique {j j' : Fin T.k} {a a' τ : Fin T.m} (ha : a ∈ T.acts j)
    (ha' : a' ∈ T.acts j') (hp : T.parent j = T.parent j') (h1 : T.Anc a τ) (h2 : T.Anc a' τ) :
    a = a' := by
  have key : ∀ j j' a a', a ∈ T.acts j → a' ∈ T.acts j' → T.parent j = T.parent j' →
      T.Anc a a' → a = a' := by
    intro j j' a a' ha ha' hp h
    rcases (ep_anc_child T ((ep_mem_acts T).1 ha')).1 h with h | h
    · exact h
    · rw [← hp] at h; exact absurd h (ep_not_anc_parent T ha)
  rcases ep_anc_total T h1 h2 with h | h
  · exact key j j' a a' ha ha' hp h
  · exact (key j' j a' a ha' ha hp.symm h).symm

theorem ep_child_exists {σ τ : Fin T.m} (h : T.Anc σ τ) (hne : τ ≠ σ) :
    ∃ j a, T.parent j = σ ∧ a ∈ T.acts j ∧ T.Anc a τ := by
  induction h with
  | refl => exact absurd rfl hne
  | @tail c d hσc hcd ih =>
    obtain ⟨j, hj, rfl⟩ := hcd
    by_cases hc : T.parent j = σ
    · exact ⟨j, d, hc, (ep_mem_acts T).2 hj, Relation.ReflTransGen.refl⟩
    · obtain ⟨j0, a0, h0, ha0, hanc⟩ := ih hc
      exact ⟨j0, a0, h0, ha0, Relation.ReflTransGen.tail hanc ⟨j, hj, rfl⟩⟩

/-- subtree split: the subtree of `σ` is `σ` plus the disjoint subtrees of its child actions -/
theorem ep_split (f : Fin T.m → ℝ) (σ : Fin T.m) :
    ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc σ τ), f τ =
      f σ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ),
        ∑ a ∈ T.acts j, ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc a τ), f τ := by
  have hpt : ∀ τ, (if T.Anc σ τ then f τ else 0) = (if τ = σ then f τ else 0) +
      ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ),
        ∑ a ∈ T.acts j, (if T.Anc a τ then f τ else 0) := by
    intro τ
    by_cases hτ : τ = σ
    · subst hτ
      have hr : T.Anc τ τ := Relation.ReflTransGen.refl
      rw [if_pos hr, if_pos rfl]
      have : ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ),
          ∑ a ∈ T.acts j, (if T.Anc a τ then f τ else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j hj
        apply Finset.sum_eq_zero
        intro a ha
        rw [if_neg]
        rw [← (Finset.mem_filter.1 hj).2]
        exact ep_not_anc_parent T ha
      rw [this, add_zero]
    · rw [if_neg hτ, zero_add]
      by_cases hA : T.Anc σ τ
      · rw [if_pos hA]
        obtain ⟨j0, a0, h0, ha0, hanc⟩ := ep_child_exists T hA hτ
        have hj0 : j0 ∈ Finset.univ.filter (fun j => T.parent j = σ) := by simp [h0]
        rw [Finset.sum_eq_single_of_mem j0 hj0]
        · rw [Finset.sum_eq_single_of_mem a0 ha0]
          · rw [if_pos hanc]
          · intro a ha hne
            rw [if_neg]
            intro h
            exact hne (ep_child_unique T ha ha0 rfl h hanc)
        · intro j hj hne
          apply Finset.sum_eq_zero
          intro a ha
          rw [if_neg]
          intro h
          have e := ep_child_unique T ha ha0 (by rw [(Finset.mem_filter.1 hj).2, h0]) h hanc
          subst e
          apply hne
          have h1 := (ep_mem_acts T).1 ha
          have h2 := (ep_mem_acts T).1 ha0
          rw [h1] at h2; exact Option.some_inj.1 h2
      · rw [if_neg hA]
        symm
        apply Finset.sum_eq_zero
        intro j hj
        apply Finset.sum_eq_zero
        intro a ha
        rw [if_neg]
        intro h
        apply hA
        have hσa : T.Anc σ a := Relation.ReflTransGen.tail Relation.ReflTransGen.refl
          ⟨j, (ep_mem_acts T).1 ha, (Finset.mem_filter.1 hj).2⟩
        exact hσa.trans h
  rw [Finset.sum_filter, Finset.sum_congr rfl (fun τ _ => hpt τ), Finset.sum_add_distrib,
    Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_filter]

/-- subtree sum -/
noncomputable def ep_S (u x : Fin T.m → ℝ) (σ : Fin T.m) : ℝ :=
  ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc σ τ), u τ * x τ

/-- local value of a decision point -/
noncomputable def ep_V (u x : Fin T.m → ℝ) (j : Fin T.k) : ℝ :=
  (∑ a ∈ T.acts j, ep_S T u x a) / x (T.parent j)

theorem ep_subVal (u x : Fin T.m → ℝ) (σ : Fin T.m) : T.subVal u x σ = ep_S T u x σ / x σ := rfl

theorem ep_bell (u x : Fin T.m → ℝ) (hpos : ∀ σ, 0 < x σ) (τ : Fin T.m) :
    T.subVal u x τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), ep_V T u x j := by
  rw [ep_subVal]
  unfold ep_S
  rw [ep_split T (fun τ => u τ * x τ) τ]
  have : ∀ j ∈ Finset.univ.filter (fun j => T.parent j = τ), ep_V T u x j =
      (∑ a ∈ T.acts j, ep_S T u x a) / x τ := by
    intro j hj
    unfold ep_V
    rw [(Finset.mem_filter.1 hj).2]
  rw [Finset.sum_congr rfl this, ← Finset.sum_div]
  have hx := (hpos τ).ne'
  unfold ep_S
  field_simp

theorem ep_S_abs (u x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (a : Fin T.m) :
    |ep_S T u x a| ≤ (∑ τ, |u τ|) * x a := by
  unfold ep_S
  calc |∑ τ ∈ Finset.univ.filter (fun τ => T.Anc a τ), u τ * x τ|
      ≤ ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc a τ), |u τ * x τ| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc a τ), |u τ| * x a := by
        apply Finset.sum_le_sum
        intro τ hτ
        rw [abs_mul, abs_of_nonneg (hx.2.2 τ)]
        exact mul_le_mul_of_nonneg_left (ep_le_anc T hx (Finset.mem_filter.1 hτ).2) (abs_nonneg _)
    _ ≤ ∑ τ, |u τ| * x a := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun τ _ _ => mul_nonneg (abs_nonneg _) (hx.2.2 a))
    _ = (∑ τ, |u τ|) * x a := by rw [Finset.sum_mul]

theorem ep_W_abs (u x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) (hpos : ∀ σ, 0 < x σ) (a : Fin T.m) :
    |T.subVal u x a| ≤ ∑ τ, |u τ| := by
  rw [ep_subVal, abs_div, abs_of_pos (hpos a), div_le_iff₀ (hpos a)]
  exact ep_S_abs T u x hx a

theorem ep_local (u x : Fin T.m → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (h : T.IsAgentPerfectBR u ε x)
    {τ : Fin T.m} {j : Fin T.k} (hτ : T.dec τ = some j) :
    T.subVal u x τ - ep_V T u x j ≤ 2 * (∑ k, |u k|) * ε * T.m := by
  obtain ⟨hx, hpos, hbr⟩ := h
  set B := ∑ k, |u k|
  set W := T.subVal u x
  have hne : (T.acts j).Nonempty := ⟨τ, (ep_mem_acts T).2 hτ⟩
  obtain ⟨b, hb, hbmax⟩ := Finset.exists_max_image (T.acts j) W hne
  have hp := hpos (T.parent j)
  have hSW : ∀ a, ep_S T u x a = x a * W a := by
    intro a
    show _ = x a * (ep_S T u x a / x a)
    field_simp [(hpos a).ne']
  have hV : x (T.parent j) * ep_V T u x j = ∑ a ∈ T.acts j, x a * W a := by
    unfold ep_V
    rw [Finset.sum_congr rfl (fun a _ => hSW a)]
    field_simp
  have hkey : x (T.parent j) * (W b - ep_V T u x j) = ∑ a ∈ T.acts j, x a * (W b - W a) := by
    rw [mul_sub, hV, hx.2.1 j, Finset.sum_mul, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    ring
  have hterm : ∀ a ∈ T.acts j, x a * (W b - W a) ≤ ε * x (T.parent j) * (2 * B) := by
    intro a ha
    have hWa := ep_W_abs T u x hx hpos a
    have hWb := ep_W_abs T u x hx hpos b
    have hd : W b - W a ≤ 2 * B := by
      have := abs_le.1 hWa; have := abs_le.1 hWb; linarith
    rcases lt_or_ge (W a) (W b) with hlt | hge
    · have h1 := hbr j a ha b hb hlt
      have h2 : 0 ≤ W b - W a := by linarith
      calc x a * (W b - W a) ≤ ε * x (T.parent j) * (W b - W a) :=
            mul_le_mul_of_nonneg_right h1 h2
        _ ≤ ε * x (T.parent j) * (2 * B) :=
            mul_le_mul_of_nonneg_left hd (mul_nonneg hε hp.le)
    · have h2 : W b - W a ≤ 0 := by linarith
      have : x a * (W b - W a) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (hpos a).le h2
      have hB : 0 ≤ B := Finset.sum_nonneg (fun k _ => abs_nonneg _)
      nlinarith [mul_nonneg (mul_nonneg hε hp.le) hB]
  have hsum : ∑ a ∈ T.acts j, x a * (W b - W a) ≤ T.m * (ε * x (T.parent j) * (2 * B)) := by
    calc ∑ a ∈ T.acts j, x a * (W b - W a) ≤ ∑ a ∈ T.acts j, ε * x (T.parent j) * (2 * B) :=
          Finset.sum_le_sum hterm
      _ = (T.acts j).card * (ε * x (T.parent j) * (2 * B)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ T.m * (ε * x (T.parent j) * (2 * B)) := by
          apply mul_le_mul_of_nonneg_right
          · have := Finset.card_le_univ (T.acts j)
            simp only [Fintype.card_fin] at this
            exact_mod_cast this
          · have hB : 0 ≤ B := Finset.sum_nonneg (fun k _ => abs_nonneg _)
            positivity
  have hτb : W τ ≤ W b := hbmax τ ((ep_mem_acts T).2 hτ)
  have h3 : x (T.parent j) * (W b - ep_V T u x j) ≤ x (T.parent j) * (2 * B * ε * T.m) := by
    rw [hkey]; nlinarith [hsum]
  have h4 := le_of_mul_le_mul_left h3 hp
  linarith

theorem ep_ip_root (u x : Fin T.m → ℝ) (hx : x ∈ T.seqPoly) : T.subVal u x T.root = ip u x := by
  rw [ep_subVal, hx.1, div_one]
  unfold ep_S ip
  rw [Finset.filter_true_of_mem (fun τ _ => ep_anc_root T τ)]

theorem ep_approx (u x : Fin T.m → ℝ) (ε : ℝ) (hε : 0 ≤ ε) (h : T.IsAgentPerfectBR u ε x)
    (y : Fin T.m → ℝ) (hy : y ∈ T.seqPoly) :
    ip u y ≤ ip u x + T.m * (2 * (∑ k, |u k|) * ε * T.m) := by
  have hx := h.1
  have hpos := h.2.1
  rw [ep_ip_eq T u (T.subVal u x) (ep_V T u x) (ep_bell T u x hpos) hy, ep_ip_root T u x hx]
  set c := 2 * (∑ k, |u k|) * ε * T.m
  have hc : 0 ≤ c := by
    have hB : 0 ≤ ∑ k, |u k| := Finset.sum_nonneg (fun k _ => abs_nonneg _)
    positivity
  have hpt : ∀ τ, -(y τ * (match T.dec τ with | none => 0 | some j => ep_V T u x j - T.subVal u x τ))
      ≤ c := by
    intro τ
    have hy0 := hy.2.2 τ
    have hy1 := ep_le_one T hy τ
    match hd : T.dec τ with
    | none => simp; exact hc
    | some j =>
      have := ep_local T u x ε hε h hd
      simp only
      nlinarith
  have : -(∑ τ, y τ * (match T.dec τ with | none => 0 | some j => ep_V T u x j - T.subVal u x τ))
      ≤ T.m * c := by
    rw [← Finset.sum_neg_distrib]
    calc _ ≤ ∑ τ : Fin T.m, c := Finset.sum_le_sum (fun τ _ => hpt τ)
      _ = T.m * c := by simp
  linarith

end EP
end ProperEqExtensive
end

section
open Filter Topology

namespace ProperEqExtensive
namespace EP2

theorem seqPoly_closed (T : TFDP) {zt : ℕ → Fin T.m → ℝ} {z : Fin T.m → ℝ}
    (h : Tendsto zt atTop (𝓝 z)) (hz : ∀ t, zt t ∈ T.seqPoly) : z ∈ T.seqPoly := by
  have hc : ∀ σ, Tendsto (fun t => zt t σ) atTop (𝓝 (z σ)) := fun σ => tendsto_pi_nhds.1 h σ
  refine ⟨?_, fun j => ?_, fun σ => ?_⟩
  · exact tendsto_nhds_unique (hc T.root) (by simp [fun t => (hz t).1])
  · have h1 := hc (T.parent j)
    have h2 : Tendsto (fun t => ∑ σ ∈ T.acts j, zt t σ) atTop (𝓝 (∑ σ ∈ T.acts j, z σ)) :=
      tendsto_finset_sum _ (fun σ _ => hc σ)
    refine tendsto_nhds_unique h1 (h2.congr (fun t => ((hz t).2.1 j).symm))
  · exact ge_of_tendsto' (hc σ) (fun t => (hz t).2.2 σ)

theorem ip_tendsto {κ : Type} [Fintype κ] {ut zt : ℕ → κ → ℝ} {u z : κ → ℝ}
    (hu : Tendsto ut atTop (𝓝 u)) (hz : Tendsto zt atTop (𝓝 z)) :
    Tendsto (fun t => ip (ut t) (zt t)) atTop (𝓝 (ip u z)) := by
  unfold ip
  exact tendsto_finset_sum _ (fun k _ => (tendsto_pi_nhds.1 hu k).mul (tendsto_pi_nhds.1 hz k))

theorem limit_best (T : TFDP) {zt : ℕ → Fin T.m → ℝ} {z : Fin T.m → ℝ} {ut : ℕ → Fin T.m → ℝ}
    {u : Fin T.m → ℝ} {εt : ℕ → ℝ} (hz : Tendsto zt atTop (𝓝 z)) (hu : Tendsto ut atTop (𝓝 u))
    (hε : Tendsto εt atTop (𝓝 0)) (hpos : ∀ t, 0 < εt t)
    (hbr : ∀ t, T.IsAgentPerfectBR (ut t) (εt t) (zt t)) :
    z ∈ T.seqPoly ∧ ∀ y ∈ T.seqPoly, ip u y ≤ ip u z := by
  refine ⟨seqPoly_closed T hz (fun t => (hbr t).1), fun y hy => ?_⟩
  have hB : Tendsto (fun t => ∑ k, |ut t k|) atTop (𝓝 (∑ k, |u k|)) :=
    tendsto_finset_sum _ (fun k _ => (tendsto_pi_nhds.1 hu k).abs)
  have hR : Tendsto (fun t => ip (ut t) (zt t) + T.m * (2 * (∑ k, |ut t k|) * εt t * T.m)) atTop
      (𝓝 (ip u z + T.m * (2 * (∑ k, |u k|) * 0 * T.m))) :=
    (ip_tendsto hu hz).add (tendsto_const_nhds.mul
      (((tendsto_const_nhds.mul hB).mul hε).mul tendsto_const_nhds))
  have hL : Tendsto (fun t => ip (ut t) y) atTop (𝓝 (ip u y)) := ip_tendsto hu tendsto_const_nhds
  have := le_of_tendsto_of_tendsto' hL hR
    (fun t => EP.ep_approx T (ut t) (zt t) (εt t) (hpos t).le (hbr t) y hy)
  simpa using this

theorem uvec_continuous (Γ : EFG) (i : Fin Γ.n) (σ : Fin (Γ.T i).m) :
    Continuous (fun x : Γ.Profile => Γ.uvec i x σ) := by
  unfold EFG.uvec
  apply continuous_list_sum
  intro t _
  exact continuous_const.mul (continuous_finset_prod _ (fun j _ =>
    (continuous_apply (t.seq j)).comp (continuous_apply j)))

theorem efpe_isNash' (Γ : EFG) (x : Γ.Profile) (h : Γ.IsExtPerfectEq x) (i : Fin Γ.n) :
    x i ∈ (Γ.T i).seqPoly ∧ ∀ y ∈ (Γ.T i).seqPoly, ip (Γ.uvec i x) y ≤ ip (Γ.uvec i x) (x i) := by
  obtain ⟨xt, εt, hpos, hε, hx, hbr⟩ := h
  have hu : Tendsto (fun t => Γ.uvec i (xt t)) atTop (𝓝 (Γ.uvec i x)) := by
    refine tendsto_pi_nhds.2 fun σ => ?_
    exact ((uvec_continuous Γ i σ).tendsto x).comp hx
  exact limit_best (Γ.T i) (tendsto_pi_nhds.1 hx i) hu hε hpos (fun t => hbr t i)

end EP2
end ProperEqExtensive
end

open ProperEqExtensive in
theorem solution (Γ : EFG) (x : Γ.Profile) (h : Γ.IsExtPerfectEq x) :
    ∀ i, x i ∈ (Γ.T i).seqPoly ∧
      ∀ y ∈ (Γ.T i).seqPoly, ip (Γ.uvec i x) y ≤ ip (Γ.uvec i x) (x i) :=
  fun i => ProperEqExtensive.EP2.efpe_isNash' Γ x h i
