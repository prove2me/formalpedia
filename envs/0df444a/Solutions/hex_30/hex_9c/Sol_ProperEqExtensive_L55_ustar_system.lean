-- Prove2me | solution 1 for ProperEqExtensive.L55.ustar_system
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T21:07:12.595627+00:00
-- url     : https://prove2.me/submissions/9b54ed85-544c-4f64-bce2-8a43e345fd20

import Mathlib
import Definitions.hex_dd.hex_37.Def_ProperEqExtensive_Seq

section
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

namespace ProperEqExtensive
namespace L41a

variable (T : TFDP)

noncomputable def l41a_hd (a : Fin T.k → Fin T.m) (τ : Fin T.m) : Fin T.m :=
  match h : T.dec τ with
  | none => τ
  | some j => if τ = a j then l41a_hd a (T.parent j) else τ
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_hd_none (a : Fin T.k → Fin T.m) {τ : Fin T.m} (h : T.dec τ = none) :
    l41a_hd T a τ = τ := by
  rw [l41a_hd]; split <;> simp_all

theorem l41a_hd_some (a : Fin T.k → Fin T.m) {τ : Fin T.m} {j : Fin T.k} (h : T.dec τ = some j) :
    l41a_hd T a τ = if τ = a j then l41a_hd T a (T.parent j) else τ := by
  rw [l41a_hd]
  split
  · simp_all
  · rename_i j' h'
    rw [h] at h'
    cases h'
    rfl

def l41a_lt (v : Fin T.m → ℝ) (τ σ : Fin T.m) : Prop :=
  v σ < v τ ∨ (v σ = v τ ∧ (T.depth τ < T.depth σ ∨ (T.depth τ = T.depth σ ∧ τ < σ)))

theorem l41a_lt_irrefl (v : Fin T.m → ℝ) (τ : Fin T.m) : ¬ l41a_lt T v τ τ := by
  unfold l41a_lt
  rintro (h | ⟨_, h | ⟨_, h⟩⟩) <;> exact lt_irrefl _ h

theorem l41a_lt_trans (v : Fin T.m → ℝ) {a b c : Fin T.m} (h1 : l41a_lt T v a b)
    (h2 : l41a_lt T v b c) : l41a_lt T v a c := by
  unfold l41a_lt at *
  rcases h1 with h1 | ⟨e1, h1⟩ <;> rcases h2 with h2 | ⟨e2, h2⟩
  · left; linarith
  · left; linarith
  · left; linarith
  · right
    refine ⟨by linarith, ?_⟩
    rcases h1 with h1 | ⟨d1, h1⟩ <;> rcases h2 with h2 | ⟨d2, h2⟩
    · left; omega
    · left; omega
    · left; omega
    · right; exact ⟨by omega, lt_trans h1 h2⟩

theorem l41a_lt_total (v : Fin T.m → ℝ) {τ σ : Fin T.m} (hne : τ ≠ σ) :
    l41a_lt T v τ σ ∨ l41a_lt T v σ τ := by
  unfold l41a_lt
  rcases lt_trichotomy (v σ) (v τ) with h | h | h
  · exact Or.inl (Or.inl h)
  · rcases lt_trichotomy (T.depth τ) (T.depth σ) with d | d | d
    · exact Or.inl (Or.inr ⟨h, Or.inl d⟩)
    · rcases lt_trichotomy τ σ with e | e | e
      · exact Or.inl (Or.inr ⟨h, Or.inr ⟨d, e⟩⟩)
      · exact absurd e hne
      · exact Or.inr (Or.inr ⟨h.symm, Or.inr ⟨d.symm, e⟩⟩)
    · exact Or.inr (Or.inr ⟨h.symm, Or.inl d⟩)
  · exact Or.inr (Or.inl h)

noncomputable def l41a_kk (v : Fin T.m → ℝ) (σ : Fin T.m) : ℕ :=
  (Finset.univ.filter (fun τ => l41a_lt T v τ σ)).card

theorem l41a_kk_lt (v : Fin T.m → ℝ) {τ σ : Fin T.m} (h : l41a_lt T v τ σ) :
    l41a_kk T v τ < l41a_kk T v σ := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · exact ⟨τ, by simp [h], by simp [l41a_lt_irrefl]⟩
  · intro b hb
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
    exact l41a_lt_trans T v hb h

theorem l41a_kk_inj (v : Fin T.m → ℝ) {τ σ : Fin T.m} (h : l41a_kk T v τ = l41a_kk T v σ) :
    τ = σ := by
  by_contra hne
  rcases l41a_lt_total T v hne with h1 | h1
  · have := l41a_kk_lt T v h1; omega
  · have := l41a_kk_lt T v h1; omega

theorem l41a_kk_lt_m (v : Fin T.m → ℝ) (σ : Fin T.m) : l41a_kk T v σ < T.m := by
  unfold l41a_kk
  calc _ < (Finset.univ : Finset (Fin T.m)).card :=
        Finset.card_lt_card ((Finset.filter_ssubset (p := fun τ => l41a_lt T v τ σ)).2 ⟨σ, Finset.mem_univ _, l41a_lt_irrefl T v σ⟩)
    _ = T.m := by simp

theorem l41a_v_le_root (v : Fin T.m → ℝ) (hv : ∀ j, ∀ b ∈ T.acts j, v b ≤ v (T.parent j))
    (τ : Fin T.m) : v τ ≤ v T.root := by
  match h : T.dec τ with
  | none => rw [(T.dec_eq_none_iff τ).1 h]
  | some j =>
    exact (hv j τ ((l41a_mem_acts T).2 h)).trans (l41a_v_le_root v hv (T.parent j))
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_kk_root (v : Fin T.m → ℝ) (hv : ∀ j, ∀ b ∈ T.acts j, v b ≤ v (T.parent j)) :
    l41a_kk T v T.root = 0 := by
  unfold l41a_kk
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro τ _ h
  have h1 := l41a_v_le_root T v hv τ
  unfold l41a_lt at h
  rcases h with h | ⟨_, h | ⟨d, h⟩⟩
  · linarith
  · by_cases hτ : τ = T.root
    · subst hτ; exact lt_irrefl _ h
    · have := l41a_depth_root_lt T hτ; omega
  · have hτ : τ ≠ T.root := ne_of_lt h
    have := l41a_depth_root_lt T hτ; omega

theorem l41a_inv (v : Fin T.m → ℝ) (hv : ∀ j, ∀ b ∈ T.acts j, v b ≤ v (T.parent j))
    (a : Fin T.k → Fin T.m) (hav : ∀ j, v (a j) = v (T.parent j)) (r : ℝ) (τ : Fin T.m) :
    ∃ S : Finset (Fin T.m),
      l41a_x T a (fun b => r ^ l41a_kk T v b) τ =
        r ^ l41a_kk T v (l41a_hd T a τ) - ∑ b ∈ S, r ^ l41a_kk T v b ∧
      (∀ b ∈ S, l41a_kk T v (l41a_hd T a τ) < l41a_kk T v b) ∧
      (∀ b ∈ S, ∃ j, T.dec b = some j ∧ T.depth (T.parent j) < T.depth τ) ∧
      v (l41a_hd T a τ) = v τ ∧ T.depth (l41a_hd T a τ) ≤ T.depth τ := by
  match h : T.dec τ with
  | none =>
    have hτ := (T.dec_eq_none_iff τ).1 h
    refine ⟨∅, ?_, by simp, by simp, ?_, ?_⟩
    · rw [l41a_x_none T a _ h, l41a_hd_none T a h, hτ, l41a_kk_root T v hv]; simp
    · rw [l41a_hd_none T a h]
    · rw [l41a_hd_none T a h]
  | some j =>
    rw [l41a_x_some T a _ h, l41a_hd_some T a h]
    by_cases hτ : τ = a j
    · rw [if_pos hτ, if_pos hτ]
      obtain ⟨S, h1, h2, h3, h4, h5⟩ := l41a_inv v hv a hav r (T.parent j)
      have hlt := T.depth_lt τ j h
      have hdisj : Disjoint S ((T.acts j).erase τ) := by
        rw [Finset.disjoint_left]
        intro b hb1 hb2
        obtain ⟨j', hj', hd'⟩ := h3 b hb1
        have := (l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb2)
        rw [hj'] at this
        cases this
        exact lt_irrefl _ hd'
      refine ⟨S ∪ (T.acts j).erase τ, ?_, ?_, ?_, ?_, ?_⟩
      · rw [Finset.sum_union hdisj, h1]; ring
      · intro b hb
        rcases Finset.mem_union.1 hb with hb | hb
        · exact h2 b hb
        · apply l41a_kk_lt
          have hbj := Finset.mem_of_mem_erase hb
          have hvb := hv j b hbj
          have hdb := T.depth_lt b j ((l41a_mem_acts T).1 hbj)
          unfold l41a_lt
          rcases (hvb.trans_eq h4.symm).lt_or_eq with e | e
          · exact Or.inl e
          · exact Or.inr ⟨e, Or.inl (by omega)⟩
      · intro b hb
        rcases Finset.mem_union.1 hb with hb | hb
        · obtain ⟨j', hj', hd'⟩ := h3 b hb
          exact ⟨j', hj', by omega⟩
        · exact ⟨j, (l41a_mem_acts T).1 (Finset.mem_of_mem_erase hb), hlt⟩
      · rw [h4, hτ, hav j]
      · omega
    · rw [if_neg hτ, if_neg hτ]
      exact ⟨∅, by simp, by simp, by simp, rfl, le_refl _⟩
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

theorem l41a_geom {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 3) (K m : ℕ) :
    ∑ i ∈ Finset.Ico (K + 1) m, r ^ i ≤ r ^ K / 2 := by
  rw [Finset.sum_Ico_eq_sum_range]
  have : ∑ k ∈ Finset.range (m - (K + 1)), r ^ (K + 1 + k) =
      r ^ (K + 1) * ∑ k ∈ Finset.range (m - (K + 1)), r ^ k := by
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl (fun k _ => pow_add _ _ _)
  rw [this]
  have hg : ∑ k ∈ Finset.range (m - (K + 1)), r ^ k ≤ 3 / 2 := by
    have hr1 : r ≠ 1 := by intro h; rw [h] at h1; norm_num at h1
    rw [geom_sum_eq hr1, div_le_iff_of_neg (by linarith)]
    have hpow : 0 ≤ r ^ (m - (K + 1)) := pow_nonneg h0 _
    nlinarith
  have hK := pow_nonneg h0 K
  calc r ^ (K + 1) * ∑ k ∈ Finset.range (m - (K + 1)), r ^ k ≤ r ^ (K + 1) * (3 / 2) :=
        mul_le_mul_of_nonneg_left hg (pow_nonneg h0 _)
    _ ≤ r ^ K / 2 := by rw [pow_succ]; nlinarith

theorem l41a_sumS (v : Fin T.m → ℝ) {r : ℝ} (h0 : 0 ≤ r) (h1 : r ≤ 1 / 3) (K : ℕ)
    (S : Finset (Fin T.m)) (hS : ∀ b ∈ S, K < l41a_kk T v b) :
    ∑ b ∈ S, r ^ l41a_kk T v b ≤ r ^ K / 2 := by
  rw [← Finset.sum_image (f := fun i => r ^ i) (fun x _ y _ h => l41a_kk_inj T v h)]
  calc ∑ i ∈ S.image (l41a_kk T v), r ^ i ≤ ∑ i ∈ Finset.Ico (K + 1) T.m, r ^ i := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi
          obtain ⟨b, hb, rfl⟩ := Finset.mem_image.1 hi
          exact Finset.mem_Ico.2 ⟨hS b hb, l41a_kk_lt_m T v b⟩
        · intro _ _ _; exact pow_nonneg h0 _
    _ ≤ r ^ K / 2 := l41a_geom h0 h1 K T.m

theorem l41a_main (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 2 / 3) :
    ∃ x, T.IsSeqProperBR u ε x ∧ ∀ σ, (ε / 2) ^ T.m ≤ x σ := by
  have hv : ∀ j, ∀ b ∈ T.acts j, T.ustar u b ≤ T.ustar u (T.parent j) :=
    fun j b hb => l41a_ustar_le_parent T u hb
  choose a ha hav using l41a_ustar_best T u
  have hr0 : 0 < ε / 2 := by positivity
  have hr1 : ε / 2 ≤ 1 / 3 := by linarith
  have bounds : ∀ τ,
      (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a τ) / 2 ≤
        l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) τ ∧
      l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) τ ≤
        (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a τ) ∧
      T.ustar u (l41a_hd T a τ) = T.ustar u τ := by
    intro τ
    obtain ⟨S, h1, h2, _, h4, _⟩ := l41a_inv T (T.ustar u) hv a hav (ε / 2) τ
    have hs := l41a_sumS T (T.ustar u) hr0.le hr1 _ S h2
    have hs0 : 0 ≤ ∑ b ∈ S, (ε / 2) ^ l41a_kk T (T.ustar u) b :=
      Finset.sum_nonneg (fun _ _ => pow_nonneg hr0.le _)
    exact ⟨by rw [h1]; linarith, by rw [h1]; linarith, h4⟩
  have hpos : ∀ τ, 0 < l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) τ :=
    fun τ => lt_of_lt_of_le (by positivity) (bounds τ).1
  refine ⟨l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b),
    ⟨l41a_x_mem T a ha _ (fun τ => (hpos τ).le), hpos, ?_⟩, ?_⟩
  · intro σ σ' hlt
    obtain ⟨_, b2, b3⟩ := bounds σ
    obtain ⟨c1, _, c3⟩ := bounds σ'
    have hk : l41a_kk T (T.ustar u) (l41a_hd T a σ') < l41a_kk T (T.ustar u) (l41a_hd T a σ) :=
      l41a_kk_lt T _ (Or.inl (by rw [b3, c3]; exact hlt))
    calc _ ≤ (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ) := b2
      _ ≤ (ε / 2) ^ (l41a_kk T (T.ustar u) (l41a_hd T a σ') + 1) :=
          pow_le_pow_of_le_one hr0.le (by linarith) hk
      _ = (ε / 2) * (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ') := by ring
      _ ≤ (ε / 2) * (2 * l41a_x T a (fun b => (ε / 2) ^ l41a_kk T (T.ustar u) b) σ') := by
          gcongr; linarith
      _ = _ := by ring
  · intro σ
    obtain ⟨b1, _, _⟩ := bounds σ
    have hK := l41a_kk_lt_m T (T.ustar u) (l41a_hd T a σ)
    have hp := pow_nonneg hr0.le (l41a_kk T (T.ustar u) (l41a_hd T a σ))
    calc (ε / 2) ^ T.m ≤ (ε / 2) ^ (l41a_kk T (T.ustar u) (l41a_hd T a σ) + 1) :=
          pow_le_pow_of_le_one hr0.le (by linarith) (by omega)
      _ = (ε / 2) * (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ) := by ring
      _ ≤ (ε / 2) ^ l41a_kk T (T.ustar u) (l41a_hd T a σ) / 2 := by nlinarith
      _ ≤ _ := b1

end L41a
end ProperEqExtensive

open ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace ALG
open L41a

variable (T : TFDP)

noncomputable def alg_dl (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (τ : Fin T.m) : ℝ :=
  match T.dec τ with
  | none => 0
  | some j => W (b j) - W τ

theorem alg_dl_none (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) {τ : Fin T.m}
    (h : T.dec τ = none) : alg_dl T W b τ = 0 := by
  unfold alg_dl; rw [h]

theorem alg_dl_some (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) {τ : Fin T.m} {j : Fin T.k}
    (h : T.dec τ = some j) : alg_dl T W b τ = W (b j) - W τ := by
  unfold alg_dl; rw [h]

theorem alg_sum_dec (g : Fin T.k → Fin T.m → ℝ) :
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
  rw [(l41a_mem_acts T).1 ha]

theorem alg_ip_eq (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m)
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    {x : Fin T.m → ℝ} (hx : x ∈ T.seqPoly) :
    ip u x = W T.root - ∑ τ, x τ * alg_dl T W b τ := by
  have hsplit : ip u x = ∑ a, W a * x a - ∑ j, W (b j) * x (T.parent j) := by
    unfold ip
    have e : ∀ τ, u τ * x τ = W τ * x τ -
        (∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j)) * x τ := by
      intro τ
      have := hbell τ
      rw [show u τ = W τ - ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j) by linarith]
      ring
    rw [Finset.sum_congr rfl (fun τ _ => e τ), Finset.sum_sub_distrib]
    congr 1
    rw [← Finset.sum_fiberwise Finset.univ T.parent (fun j => W (b j) * x (T.parent j))]
    refine Finset.sum_congr rfl (fun τ _ => ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun j hj => ?_)
    rw [(Finset.mem_filter.1 hj).2]
  have hflow : ∑ j, W (b j) * x (T.parent j) =
      ∑ a, (match T.dec a with | none => 0 | some j => W (b j) * x a) := by
    rw [alg_sum_dec T (fun j a => W (b j) * x a)]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    rw [hx.2.1 j, Finset.mul_sum]
  rw [hsplit, hflow, ← Finset.sum_sub_distrib]
  have hpt : ∀ a, W a * x a - (match T.dec a with | none => 0 | some j => W (b j) * x a) =
      (if a = T.root then W T.root else 0) - x a * alg_dl T W b a := by
    intro a
    match h : T.dec a with
    | none =>
      have ha := (T.dec_eq_none_iff a).1 h
      subst ha
      rw [alg_dl_none T W b h, if_pos rfl, hx.1]; ring
    | some j =>
      have ha : a ≠ T.root := fun e => by rw [(T.dec_eq_none_iff a).2 e] at h; cases h
      rw [alg_dl_some T W b h, if_neg ha]; ring
  rw [Finset.sum_congr rfl (fun a _ => hpt a), Finset.sum_sub_distrib, Finset.sum_ite_eq']
  simp

theorem alg_dl_nonneg (W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j)) (τ : Fin T.m) : 0 ≤ alg_dl T W b τ := by
  match h : T.dec τ with
  | none => rw [alg_dl_none T W b h]
  | some j =>
    rw [alg_dl_some T W b h]
    have := hmax j τ ((l41a_mem_acts T).2 h)
    linarith

theorem alg_pure_path (σ : Fin T.m) (c : Fin T.k → Fin T.m)
    (hc : ∀ j a, a ∈ T.acts j → T.Anc a σ → c j = a) (τ : Fin T.m) (hτ : T.Anc τ σ) :
    l41a_x T c 0 τ = 1 := by
  match h : T.dec τ with
  | none => exact l41a_x_none T _ 0 h
  | some j =>
    rw [l41a_x_some T _ 0 h]
    have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
    rw [if_pos (hc j τ hτa hτ).symm]
    simp only [Pi.zero_apply, Finset.sum_const_zero, sub_zero]
    have hp : T.Anc (T.parent j) σ :=
      Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨j, h, rfl⟩) hτ
    exact alg_pure_path σ c hc (T.parent j) hp
termination_by T.depth τ
decreasing_by exact T.depth_lt τ j h

noncomputable def alg_c (σ : Fin T.m) (b : Fin T.k → Fin T.m) (j : Fin T.k) : Fin T.m :=
  if h : ∃ a ∈ T.acts j, T.Anc a σ then h.choose else b j

theorem alg_ustar_eq (u W : Fin T.m → ℝ) (b : Fin T.k → Fin T.m) (hb : ∀ j, b j ∈ T.acts j)
    (hmax : ∀ j, ∀ a ∈ T.acts j, W a ≤ W (b j))
    (hbell : ∀ τ, W τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), W (b j))
    (σ : Fin T.m) :
    T.ustar u σ = W T.root - ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
  have hdl := alg_dl_nonneg T W b hmax
  apply le_antisymm
  · rw [l41a_ustar_eq]
    apply csSup_le ((l41a_face_nonempty T σ).image _)
    rintro _ ⟨x, hx, rfl⟩
    show ip u x ≤ _
    rw [alg_ip_eq T u W b hbell hx.1]
    have h1 : ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), x τ * alg_dl T W b τ := by
      refine Finset.sum_congr rfl (fun τ hτ => ?_)
      have hA := (Finset.mem_filter.1 hτ).2
      have : x τ = 1 := le_antisymm (l41a_le_one T hx.1 τ) (hx.2 ▸ l41a_le_anc T hx.1 hA)
      rw [this, one_mul]
    have h2 : ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), x τ * alg_dl T W b τ ≤
        ∑ τ, x τ * alg_dl T W b τ :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        (fun τ _ _ => mul_nonneg (hx.1.2.2 τ) (hdl τ))
    linarith
  · have hcs : ∀ j a, a ∈ T.acts j → T.Anc a σ → alg_c T σ b j = a := by
      intro j a ha hA
      have hex : ∃ a ∈ T.acts j, T.Anc a σ := ⟨a, ha, hA⟩
      unfold alg_c
      rw [dif_pos hex]
      exact l41a_act_unique T hex.choose_spec.1 ha hex.choose_spec.2 hA
    have hcm : ∀ j, alg_c T σ b j ∈ T.acts j := by
      intro j
      unfold alg_c
      split_ifs with h
      · exact h.choose_spec.1
      · exact hb j
    set z := l41a_x T (alg_c T σ b) 0 with hz
    have hzmem : z ∈ T.seqPoly := l41a_x_mem T _ hcm 0 (l41a_pure_nonneg T _)
    have hzσ : z σ = 1 := alg_pure_path T σ _ hcs σ Relation.ReflTransGen.refl
    have hle : ip u z ≤ T.ustar u σ := by
      rw [l41a_ustar_eq]
      exact le_csSup (l41a_bdd T u σ) ⟨z, ⟨hzmem, hzσ⟩, rfl⟩
    rw [alg_ip_eq T u W b hbell hzmem] at hle
    have hsum : ∑ τ, z τ * alg_dl T W b τ =
        ∑ τ ∈ Finset.univ.filter (fun τ => T.Anc τ σ), alg_dl T W b τ := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun τ _ => ?_)
      split_ifs with hA
      · rw [hz, alg_pure_path T σ _ hcs τ hA, one_mul]
      · match h : T.dec τ with
        | none => rw [alg_dl_none T W b h, mul_zero]
        | some j =>
          rw [hz, l41a_x_some T _ 0 h]
          split_ifs with hτ
          · have : alg_dl T W b τ = 0 := by
              rw [alg_dl_some T W b h]
              have hc : alg_c T σ b j = b j := by
                unfold alg_c
                rw [dif_neg]
                rintro ⟨a, ha, hAa⟩
                have := hcs j a ha hAa
                exact hA (by rw [hτ, this]; exact hAa)
              rw [hτ, hc]; ring
            rw [this, mul_zero]
          · simp
    linarith

end ALG
end ProperEqExtensive
end

section
open Classical

namespace ProperEqExtensive
namespace L55
open L41a ALG

theorem ustar_system' (T : TFDP) (u : Fin T.m → ℝ) (Ws : Fin T.m → Fin T.m → ℝ)
    (Wd : Fin T.m → Fin T.k → ℝ)
    (h1 : ∀ σ σ', Ws σ σ' = u σ' + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ'), Wd σ j)
    (h2 : ∀ σ j a, a ∈ T.acts j → T.Anc a σ → Wd σ j = Ws σ a)
    (h3 : ∀ σ j, (∀ a ∈ T.acts j, ¬ T.Anc a σ) →
      (∀ a ∈ T.acts j, Ws σ a ≤ Wd σ j) ∧ ∃ a ∈ T.acts j, Wd σ j = Ws σ a)
    (σ : Fin T.m) : Ws σ T.root = T.ustar u σ := by
  have hna : ∀ j, ¬ (∃ a ∈ T.acts j, T.Anc a σ) → ∀ a ∈ T.acts j, ¬ T.Anc a σ :=
    fun j h a ha hA => h ⟨a, ha, hA⟩
  let c : Fin T.k → Fin T.m := fun j =>
    if h : ∃ a ∈ T.acts j, T.Anc a σ then h.choose else (h3 σ j (hna j h)).2.choose
  have hcmem : ∀ j, c j ∈ T.acts j := by
    intro j
    simp only [c]
    split_ifs with h
    · exact h.choose_spec.1
    · exact (h3 σ j (hna j h)).2.choose_spec.1
  have hcanc : ∀ j a, a ∈ T.acts j → T.Anc a σ → c j = a := by
    intro j a ha hA
    have hex : ∃ a ∈ T.acts j, T.Anc a σ := ⟨a, ha, hA⟩
    simp only [c, dif_pos hex]
    exact l41a_act_unique T hex.choose_spec.1 ha hex.choose_spec.2 hA
  have hWd : ∀ j, Wd σ j = Ws σ (c j) := by
    intro j
    by_cases h : ∃ a ∈ T.acts j, T.Anc a σ
    · obtain ⟨a, ha, hA⟩ := h
      rw [hcanc j a ha hA]
      exact h2 σ j a ha hA
    · have : c j = (h3 σ j (hna j h)).2.choose := by simp only [c, dif_neg h]
      rw [this]
      exact (h3 σ j (hna j h)).2.choose_spec.2
  have hbell : ∀ τ, Ws σ τ = u τ + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = τ), Ws σ (c j) := by
    intro τ
    rw [h1]
    congr 1
    exact Finset.sum_congr rfl (fun j _ => hWd j)
  set z := l41a_x T c 0 with hz
  have hzmem : z ∈ T.seqPoly := l41a_x_mem T c hcmem 0 (l41a_pure_nonneg T c)
  have hzσ : z σ = 1 := alg_pure_path T σ c hcanc σ Relation.ReflTransGen.refl
  have hz0 : ∀ τ, z τ * alg_dl T (Ws σ) c τ = 0 := by
    intro τ
    match h : T.dec τ with
    | none => rw [alg_dl_none T _ c h, mul_zero]
    | some j =>
      rw [hz, l41a_x_some T c 0 h]
      split_ifs with hτ
      · rw [alg_dl_some T _ c h, ← hτ, sub_self, mul_zero]
      · simp
  have hipz : ip u z = Ws σ T.root := by
    rw [alg_ip_eq T u (Ws σ) c hbell hzmem, Finset.sum_eq_zero (fun τ _ => hz0 τ), sub_zero]
  apply le_antisymm
  · rw [← hipz, l41a_ustar_eq]
    exact le_csSup (l41a_bdd T u σ) ⟨z, ⟨hzmem, hzσ⟩, rfl⟩
  · rw [l41a_ustar_eq]
    apply csSup_le ((l41a_face_nonempty T σ).image _)
    rintro _ ⟨x, hx, rfl⟩
    show ip u x ≤ _
    rw [alg_ip_eq T u (Ws σ) c hbell hx.1]
    have hnn : 0 ≤ ∑ τ, x τ * alg_dl T (Ws σ) c τ := by
      apply Finset.sum_nonneg
      intro τ _
      match h : T.dec τ with
      | none => rw [alg_dl_none T _ c h, mul_zero]
      | some j =>
        rw [alg_dl_some T _ c h]
        have hτa : τ ∈ T.acts j := (l41a_mem_acts T).2 h
        by_cases hex : ∃ a ∈ T.acts j, T.Anc a σ
        · obtain ⟨a, ha, hA⟩ := hex
          rw [hcanc j a ha hA]
          by_cases hτe : τ = a
          · rw [hτe, sub_self, mul_zero]
          · have hxa : x a = 1 :=
              le_antisymm (l41a_le_one T hx.1 a) (hx.2 ▸ l41a_le_anc T hx.1 hA)
            have hsum : x τ + x a ≤ x (T.parent j) := by
              rw [hx.1.2.1 j, ← Finset.sum_pair hτe]
              apply Finset.sum_le_sum_of_subset_of_nonneg
              · intro y hy
                simp only [Finset.mem_insert, Finset.mem_singleton] at hy
                rcases hy with rfl | rfl
                · exact hτa
                · exact ha
              · intro i _ _; exact hx.1.2.2 i
            have hp1 := l41a_le_one T hx.1 (T.parent j)
            have hx0 : x τ = 0 := le_antisymm (by linarith) (hx.1.2.2 τ)
            rw [hx0, zero_mul]
        · have hle := (h3 σ j (hna j hex)).1 τ hτa
          rw [hWd j] at hle
          exact mul_nonneg (hx.1.2.2 τ) (by linarith)
    linarith

end L55
end ProperEqExtensive
end

open ProperEqExtensive in
theorem solution (T : TFDP) (u : Fin T.m → ℝ) (Ws : Fin T.m → Fin T.m → ℝ)
    (Wd : Fin T.m → Fin T.k → ℝ)
    (h1 : ∀ σ σ', Ws σ σ' = u σ' + ∑ j ∈ Finset.univ.filter (fun j => T.parent j = σ'), Wd σ j)
    (h2 : ∀ σ j a, a ∈ T.acts j → T.Anc a σ → Wd σ j = Ws σ a)
    (h3 : ∀ σ j, (∀ a ∈ T.acts j, ¬ T.Anc a σ) →
      (∀ a ∈ T.acts j, Ws σ a ≤ Wd σ j) ∧ ∃ a ∈ T.acts j, Wd σ j = Ws σ a)
    (σ : Fin T.m) : Ws σ T.root = T.ustar u σ :=
  ProperEqExtensive.L55.ustar_system' T u Ws Wd h1 h2 h3 σ
