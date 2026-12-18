-- Prove2me | solution 1 for ProperEqExtensive.Sec4.ustar_parent_eq_max
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T12:23:37.404004+00:00
-- url     : https://prove2.me/submissions/756a3654-a148-4b5c-b2e8-53096720b9b6

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

open Classical

namespace ProperEqExtensive
namespace L41a

variable (T : TFDP)

theorem l41a_mem_acts {j : Fin T.k} {σ : Fin T.m} : σ ∈ T.acts j ↔ T.dec σ = some j := by
  simp [TFDP.acts]

theorem l41a_anc_depth_le {a b : Fin T.m} (h : T.Anc a b) : T.depth a ≤ T.depth b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact ih.trans (T.depth_lt _ j hj).le

theorem l41a_anc_child {c σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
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

theorem l41a_anc_root' {c : Fin T.m} (h : T.Anc c T.root) : c = T.root := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, _, j', hj', _⟩
  · exact h1.symm
  · have := (T.dec_eq_none_iff T.root).2 rfl
    rw [this] at hj'
    cases hj'

theorem l41a_anc_lt {a b : Fin T.m} (h : T.Anc a b) (hne : a ≠ b) : T.depth a < T.depth b := by
  rcases (Relation.ReflTransGen.cases_tail_iff _ _ _).1 h with h1 | ⟨d, hd, j', hj', rfl⟩
  · exact absurd h1.symm hne
  · exact (l41a_anc_depth_le T hd).trans_lt (T.depth_lt _ j' hj')

theorem l41a_anc_total {a b τ : Fin T.m} (h1 : T.Anc a τ) (h2 : T.Anc b τ) :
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

theorem l41a_not_anc_parent {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    ¬ T.Anc b (T.parent j) := by
  intro h
  have := l41a_anc_depth_le T h
  have := T.depth_lt b j ((l41a_mem_acts T).1 hb)
  omega

theorem l41a_act_unique {j : Fin T.k} {a b τ : Fin T.m} (ha : a ∈ T.acts j) (hb : b ∈ T.acts j)
    (h1 : T.Anc a τ) (h2 : T.Anc b τ) : a = b := by
  have key : ∀ a b, a ∈ T.acts j → b ∈ T.acts j → T.Anc a b → a = b := by
    intro a b ha hb h
    rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
    · exact h
    · exact absurd h (l41a_not_anc_parent T ha)
  rcases l41a_anc_total T h1 h2 with h | h
  · exact key a b ha hb h
  · exact (key b a hb ha h).symm

theorem l41a_anc_root (τ : Fin T.m) : T.Anc T.root τ := by
  match h : T.dec τ with
  | none =>
    rw [(T.dec_eq_none_iff τ).1 h]
    exact Relation.ReflTransGen.refl
  | some j => exact Relation.ReflTransGen.tail (l41a_anc_root (T.parent j)) ⟨j, h, rfl⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_depth_root_lt {τ : Fin T.m} (h : τ ≠ T.root) : T.depth T.root < T.depth τ :=
  l41a_anc_lt T (l41a_anc_root T τ) (Ne.symm h)

/-! sequence-form facts -/

theorem l41a_le_parent {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : x τ ≤ x (T.parent j) := by
  rw [hx.2.1 j]
  exact Finset.single_le_sum (fun i _ => hx.2.2 i) ((l41a_mem_acts T).2 h)

theorem l41a_le_anc {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) {b τ : Fin T.m} (h : T.Anc b τ) :
    x τ ≤ x b := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (l41a_le_parent T hx hj).trans ih

theorem l41a_le_one {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) (τ : Fin T.m) : x τ ≤ 1 := by
  have := l41a_le_anc T hx (l41a_anc_root T τ)
  rwa [hx.1] at this

def face (σ : Fin T.m) : Set (Fin T.m → ℝ) := {x | x ∈ T.seqPoly ∧ x σ = 1}

theorem l41a_ustar_eq (u : Fin T.m → ℝ) (σ : Fin T.m) :
    T.ustar u σ = sSup ((fun x => ip u x) '' face T σ) := rfl

theorem l41a_ip_le (u : Fin T.m → ℝ) {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x ≤ ∑ k, |u k| := by
  unfold ip
  apply Finset.sum_le_sum
  intro k _
  have h0 := hx.2.2 k
  have h1 := l41a_le_one T hx k
  calc u k * x k ≤ |u k * x k| := le_abs_self _
    _ = |u k| * x k := by rw [abs_mul, abs_of_nonneg h0]
    _ ≤ |u k| * 1 := by gcongr
    _ = |u k| := mul_one _

theorem l41a_bdd (u : Fin T.m → ℝ) (σ : Fin T.m) :
    BddAbove ((fun x => ip u x) '' face T σ) := by
  refine ⟨∑ k, |u k|, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  exact l41a_ip_le T u hx.1

/-! the recursive construction -/

noncomputable def l41a_x (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  match h : T.dec τ with
  | none => 1
  | some j => if τ = a j then l41a_x a w (T.parent j) - ∑ b ∈ (T.acts j).erase τ, w b else w τ
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_x_none (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) {τ : Fin T.m}
    (h : T.dec τ = none) : l41a_x T a w τ = 1 := by
  rw [l41a_x]; split <;> simp_all

theorem l41a_x_some (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : l41a_x T a w τ =
      if τ = a j then l41a_x T a w (T.parent j) - ∑ b ∈ (T.acts j).erase τ, w b else w τ := by
  rw [l41a_x]
  split
  · simp_all
  · rename_i j' h'
    rw [h] at h'
    cases h'
    rfl

theorem l41a_x_root (a : Fin T.k → Fin T.m) (w : Fin T.m → ℝ) : l41a_x T a w T.root = 1 :=
  l41a_x_none T a w ((T.dec_eq_none_iff _).2 rfl)

theorem l41a_x_flow (a : Fin T.k → Fin T.m) (ha : ∀ j, a j ∈ T.acts j) (w : Fin T.m → ℝ)
    (j : Fin T.k) : l41a_x T a w (T.parent j) = ∑ σ ∈ T.acts j, l41a_x T a w σ := by
  rw [← Finset.add_sum_erase _ _ (ha j)]
  rw [l41a_x_some T a w ((l41a_mem_acts T).1 (ha j)), if_pos rfl]
  have : ∀ b ∈ (T.acts j).erase (a j), l41a_x T a w b = w b := by
    intro b hb
    rw [l41a_x_some T a w ((l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb)),
      if_neg (Finset.ne_of_mem_erase hb)]
  rw [Finset.sum_congr rfl this]
  ring

theorem l41a_x_mem (a : Fin T.k → Fin T.m) (ha : ∀ j, a j ∈ T.acts j) (w : Fin T.m → ℝ)
    (hnn : ∀ τ, 0 ≤ l41a_x T a w τ) : l41a_x T a w ∈ T.seqPoly :=
  ⟨l41a_x_root T a w, l41a_x_flow T a ha w, hnn⟩

/-! pure strategies through a sequence -/

theorem l41a_pure_nonneg (c : Fin T.k → Fin T.m) (τ : Fin T.m) : 0 ≤ l41a_x T c 0 τ := by
  match h : T.dec τ with
  | none => rw [l41a_x_none T c 0 h]; norm_num
  | some j =>
    rw [l41a_x_some T c 0 h]
    split_ifs
    · simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
      exact l41a_pure_nonneg c (T.parent j)
    · simp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

noncomputable def l41a_choice (σ : Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ b ∈ T.acts j, T.Anc b σ then h.choose else (T.actions_nonempty j).choose

theorem l41a_choice_mem (σ : Fin T.m) (j : Fin T.k) : l41a_choice T σ j ∈ T.acts j := by
  unfold l41a_choice
  split_ifs with h
  · exact h.choose_spec.1
  · exact (l41a_mem_acts T).2 (T.actions_nonempty j).choose_spec

theorem l41a_pure_path (σ τ : Fin T.m) (hτ : T.Anc τ σ) : l41a_x T (l41a_choice T σ) 0 τ = 1 := by
  match h : T.dec τ with
  | none => exact l41a_x_none T _ 0 h
  | some j =>
    rw [l41a_x_some T _ 0 h]
    have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
    have hex : ∃ b ∈ T.acts j, T.Anc b σ := ⟨τ, hτa, hτ⟩
    have hc : τ = l41a_choice T σ j := by
      unfold l41a_choice
      rw [dif_pos hex]
      exact l41a_act_unique T hτa hex.choose_spec.1 hτ hex.choose_spec.2
    rw [if_pos hc]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hp : T.Anc (T.parent j) σ :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, h, rfl⟩) hτ
    exact l41a_pure_path σ (T.parent j) hp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_face_nonempty (σ : Fin T.m) : (face T σ).Nonempty :=
  ⟨l41a_x T (l41a_choice T σ) 0,
    l41a_x_mem T _ (l41a_choice_mem T σ) 0 (l41a_pure_nonneg T _),
    l41a_pure_path T σ σ Relation.ReflTransGen.refl⟩

/-! monotonicity of u* -/

theorem l41a_face_sub {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    face T b ⊆ face T (T.parent j) := by
  rintro x ⟨hx, hxb⟩
  refine ⟨hx, le_antisymm (l41a_le_one T hx _) ?_⟩
  rw [← hxb]
  exact l41a_le_parent T hx ((l41a_mem_acts T).1 hb)

theorem l41a_ustar_le_parent (u : Fin T.m → ℝ) {j : Fin T.k} {b : Fin T.m} (hb : b ∈ T.acts j) :
    T.ustar u b ≤ T.ustar u (T.parent j) := by
  rw [l41a_ustar_eq, l41a_ustar_eq]
  exact csSup_le_csSup (l41a_bdd T u _) ((l41a_face_nonempty T b).image _)
    (Set.image_mono (l41a_face_sub T hb))

/-! conditioning on an action -/

noncomputable def l41a_cond (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  if T.Anc a τ then x τ / x a else if ∃ b ∈ T.acts j, T.Anc b τ then 0 else x τ

noncomputable def l41a_fac (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) : ℝ :=
  if T.Anc a τ then 1 / x a else if ∃ b ∈ T.acts j, T.Anc b τ then 0 else 1

theorem l41a_cond_eq (j : Fin T.k) (a : Fin T.m) (x : Fin T.m → ℝ) (τ : Fin T.m) :
    l41a_cond T j a x τ = l41a_fac T j a x τ * x τ := by
  unfold l41a_cond l41a_fac
  split_ifs <;> ring

theorem l41a_cond_mem {j : Fin T.k} {a : Fin T.m} {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly)
    (hp : x (T.parent j) = 1) (ha : a ∈ T.acts j) (hxa : 0 < x a) :
    l41a_cond T j a x ∈ face T a := by
  have hnotS : ∀ τ, T.dec τ = none → ¬ ∃ b ∈ T.acts j, T.Anc b τ := by
    rintro τ hτ ⟨b, hb, hbτ⟩
    have h1 := l41a_anc_root' T ((T.dec_eq_none_iff τ).1 hτ ▸ hbτ)
    have h2 := (l41a_mem_acts T).1 hb
    rw [h1, (T.dec_eq_none_iff _).2 rfl] at h2
    cases h2
  have hnotA : ¬ T.Anc a T.root := by
    intro h
    have := l41a_anc_root' T h
    rw [this] at ha
    have := (l41a_mem_acts T).1 ha
    rw [(T.dec_eq_none_iff _).2 rfl] at this
    cases this
  have hrefl : T.Anc a a := Relation.ReflTransGen.refl
  refine ⟨⟨?_, ?_, ?_⟩, ?_⟩
  · unfold l41a_cond
    rw [if_neg hnotA, if_neg (hnotS _ ((T.dec_eq_none_iff _).2 rfl))]
    exact hx.1
  · intro j'
    by_cases hj : j' = j
    · subst hj
      have hpA : ¬ T.Anc a (T.parent j') := l41a_not_anc_parent T ha
      have hpS : ¬ ∃ b ∈ T.acts j', T.Anc b (T.parent j') := by
        rintro ⟨b, hb, h⟩; exact l41a_not_anc_parent T hb h
      have lhs : l41a_cond T j' a x (T.parent j') = 1 := by
        unfold l41a_cond; rw [if_neg hpA, if_neg hpS, hp]
      rw [lhs, Finset.sum_eq_single a]
      · unfold l41a_cond; rw [if_pos hrefl, div_self hxa.ne']
      · intro b hb hba
        unfold l41a_cond
        have : ¬ T.Anc a b := by
          intro h
          rcases (l41a_anc_child T ((l41a_mem_acts T).1 hb)).1 h with h | h
          · exact hba h.symm
          · exact hpA h
        rw [if_neg this, if_pos ⟨b, hb, Relation.ReflTransGen.refl⟩]
      · intro h; exact absurd ha h
    · have hfac : ∀ σ ∈ T.acts j', l41a_fac T j a x σ = l41a_fac T j a x (T.parent j') := by
        intro σ hσ
        have hd := (l41a_mem_acts T).1 hσ
        have e1 : T.Anc a σ ↔ T.Anc a (T.parent j') := by
          rw [l41a_anc_child T hd]
          constructor
          · rintro (h | h)
            · subst h
              have := (l41a_mem_acts T).1 ha
              rw [hd] at this; cases this; exact absurd rfl hj
            · exact h
          · exact Or.inr
        have e2 : (∃ b ∈ T.acts j, T.Anc b σ) ↔ ∃ b ∈ T.acts j, T.Anc b (T.parent j') := by
          constructor
          · rintro ⟨b, hb, h⟩
            rcases (l41a_anc_child T hd).1 h with h | h
            · subst h
              have := (l41a_mem_acts T).1 hb
              rw [hd] at this; cases this; exact absurd rfl hj
            · exact ⟨b, hb, h⟩
          · rintro ⟨b, hb, h⟩
            exact ⟨b, hb, (l41a_anc_child T hd).2 (Or.inr h)⟩
        unfold l41a_fac
        simp only [e1, e2]
      rw [l41a_cond_eq, Finset.sum_congr rfl (fun σ hσ => by rw [l41a_cond_eq, hfac σ hσ]),
        ← Finset.mul_sum, ← hx.2.1 j']
  · intro τ
    rw [l41a_cond_eq]
    have h0 := hx.2.2 τ
    unfold l41a_fac
    split_ifs
    · exact mul_nonneg (by positivity) h0
    · simp
    · simpa using h0
  · unfold l41a_cond; rw [if_pos hrefl, div_self hxa.ne']

theorem l41a_decomp {j : Fin T.k} {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly)
    (hp : x (T.parent j) = 1) (τ : Fin T.m) :
    x τ = ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * l41a_cond T j a x τ := by
  by_cases hS : ∃ b ∈ T.acts j, T.Anc b τ
  · obtain ⟨b, hb, hbτ⟩ := hS
    have : ∀ a ∈ (T.acts j).filter (fun a => 0 < x a),
        x a * l41a_cond T j a x τ = if b = a then x τ else 0 := by
      intro a ha
      rw [Finset.mem_filter] at ha
      unfold l41a_cond
      by_cases hab : b = a
      · subst hab
        rw [if_pos hbτ, if_pos rfl]
        have := ha.2.ne'
        field_simp
      · have : ¬ T.Anc a τ := fun h => hab (l41a_act_unique T hb ha.1 hbτ h)
        rw [if_neg this, if_pos ⟨b, hb, hbτ⟩, if_neg hab, mul_zero]
    rw [Finset.sum_congr rfl this, Finset.sum_ite_eq]
    split_ifs with h
    · rfl
    · rw [Finset.mem_filter, not_and] at h
      have h1 : x b = 0 := le_antisymm (not_lt.1 (h hb)) (hx.2.2 b)
      exact le_antisymm (h1 ▸ l41a_le_anc T hx hbτ) (hx.2.2 τ)
  · have : ∀ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * l41a_cond T j a x τ = x a * x τ := by
      intro a ha
      rw [Finset.mem_filter] at ha
      unfold l41a_cond
      rw [if_neg (fun h => hS ⟨a, ha.1, h⟩), if_neg hS]
    rw [Finset.sum_congr rfl this, ← Finset.sum_mul]
    have hsum : ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a = 1 := by
      rw [Finset.sum_filter, ← hp, hx.2.1 j]
      refine Finset.sum_congr rfl (fun a _ => ?_)
      split_ifs with h
      · rfl
      · exact (le_antisymm (not_lt.1 h) (hx.2.2 a)).symm
    rw [hsum, one_mul]

theorem l41a_ip_le_max (u : Fin T.m → ℝ) (j : Fin T.k) {x : Fin T.m → ℝ} (hx : x ∈ face T (T.parent j)) :
    ip u x ≤ (T.acts j).sup' (let ⟨σ, h⟩ := T.actions_nonempty j; ⟨σ, (l41a_mem_acts T).2 h⟩)
      (T.ustar u) := by
  set M := (T.acts j).sup' _ (T.ustar u)
  have hdec : ip u x = ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * ip u (l41a_cond T j a x) := by
    unfold ip
    rw [Finset.sum_congr rfl (fun τ _ => by rw [l41a_decomp T hx.1 hx.2 τ])]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun a _ => Finset.sum_congr rfl (fun τ _ => by ring))
  rw [hdec]
  have hsum : ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a = 1 := by
    rw [Finset.sum_filter, ← hx.2, hx.1.2.1 j]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    split_ifs with h
    · rfl
    · exact (le_antisymm (not_lt.1 h) (hx.1.2.2 a)).symm
  calc ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * ip u (l41a_cond T j a x)
      ≤ ∑ a ∈ (T.acts j).filter (fun a => 0 < x a), x a * M := by
        apply Finset.sum_le_sum
        intro a ha
        rw [Finset.mem_filter] at ha
        apply mul_le_mul_of_nonneg_left _ ha.2.le
        calc ip u (l41a_cond T j a x) ≤ T.ustar u a := by
              rw [l41a_ustar_eq]
              exact le_csSup (l41a_bdd T u a) ⟨_, l41a_cond_mem T hx.1 hx.2 ha.1 ha.2, rfl⟩
          _ ≤ M := Finset.le_sup' _ ha.1
    _ = M := by rw [← Finset.sum_mul, hsum, one_mul]

theorem l41a_ustar_best (u : Fin T.m → ℝ) (j : Fin T.k) :
    ∃ a ∈ T.acts j, T.ustar u a = T.ustar u (T.parent j) := by
  have hne : (T.acts j).Nonempty :=
    let ⟨σ, h⟩ := T.actions_nonempty j; ⟨σ, (l41a_mem_acts T).2 h⟩
  obtain ⟨a, ha, hM⟩ := Finset.exists_mem_eq_sup' hne (T.ustar u)
  refine ⟨a, ha, le_antisymm (l41a_ustar_le_parent T u ha) ?_⟩
  rw [l41a_ustar_eq T u (T.parent j)]
  apply csSup_le ((l41a_face_nonempty T _).image _)
  rintro _ ⟨x, hx, rfl⟩
  have := l41a_ip_le_max T u j hx
  rw [← hM]
  convert this using 2


end L41a
end ProperEqExtensive

namespace ProperEqExtensive.Sec4

open ProperEqExtensive

theorem ustar_parent_eq_max' (T : TFDP) (u : Fin T.m → ℝ) (j : Fin T.k) :
    (∀ a ∈ T.acts j, T.ustar u a ≤ T.ustar u (T.parent j)) ∧
      ∃ a ∈ T.acts j, T.ustar u a = T.ustar u (T.parent j) :=
  ⟨fun a ha => L41a.l41a_ustar_le_parent T u ha, L41a.l41a_ustar_best T u j⟩

end ProperEqExtensive.Sec4

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) (j : Fin T.k) :
    (∀ a ∈ T.acts j, T.ustar u a ≤ T.ustar u (T.parent j)) ∧
      ∃ a ∈ T.acts j, T.ustar u a = T.ustar u (T.parent j) :=
  ProperEqExtensive.Sec4.ustar_parent_eq_max' T u j
