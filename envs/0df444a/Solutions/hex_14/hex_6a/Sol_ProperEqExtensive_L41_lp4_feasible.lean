-- Prove2me | solution 1 for ProperEqExtensive.L41.lp4_feasible
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T10:01:52.163574+00:00
-- url     : https://prove2.me/submissions/7c58be20-a725-4da1-abf8-172d4c44c523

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
namespace LP4

noncomputable section

open Finset L41a

variable (T : TFDP) (u : Fin T.m → ℝ) (ε : ℝ)

def lev (σ : Fin T.m) : ℕ := ((univ.image (T.ustar u)).filter (fun v => T.ustar u σ < v)).card

def nA (j : Fin T.k) : ℕ := (T.acts j).card

def G (l : ℕ) : ℝ := ∏ j ∈ univ.filter (fun j => lev T u (T.parent j) = l), (1 / (nA T j : ℝ))

def E (l : ℕ) : ℝ := ∏ μ ∈ range l, (ε * G T u μ)

def tb (j : Fin T.k) : ℕ := ((T.acts j).filter (fun b => lev T u b = lev T u (T.parent j))).card

def S (j : Fin T.k) : ℝ :=
  ∑ b ∈ (T.acts j).filter (fun b => lev T u b ≠ lev T u (T.parent j)), E T u ε (lev T u b)

noncomputable def xx (σ : Fin T.m) : ℝ :=
  match h : T.dec σ with
  | none => 1
  | some j => if lev T u σ = lev T u (T.parent j) then (xx (T.parent j) - S T u ε j) / (tb T u j : ℝ)
      else E T u ε (lev T u σ)
termination_by T.depth σ
decreasing_by exact T.depth_lt σ j h

def Q (σ : Fin T.m) : ℝ :=
  ∏ j ∈ univ.filter (fun j => lev T u (T.parent j) = lev T u σ ∧ T.InSub j σ), (1 / (nA T j : ℝ))

theorem xx_none {σ : Fin T.m} (h : T.dec σ = none) : xx T u ε σ = 1 := by
  rw [xx]; split <;> simp_all

theorem xx_some {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) : xx T u ε σ =
    if lev T u σ = lev T u (T.parent j) then (xx T u ε (T.parent j) - S T u ε j) / (tb T u j : ℝ)
      else E T u ε (lev T u σ) := by
  rw [xx]
  split
  · simp_all
  · rename_i j' h'
    rw [h] at h'
    cases h'
    rfl

theorem lev_anti {σ τ : Fin T.m} (h : T.ustar u σ ≤ T.ustar u τ) : lev T u τ ≤ lev T u σ := by
  apply Finset.card_le_card
  intro v hv
  rw [Finset.mem_filter] at hv ⊢
  exact ⟨hv.1, lt_of_le_of_lt h hv.2⟩

theorem lev_lt {σ τ : Fin T.m} (h : T.ustar u σ < T.ustar u τ) : lev T u τ < lev T u σ := by
  apply Finset.card_lt_card
  rw [Finset.ssubset_iff_of_subset]
  · refine ⟨T.ustar u τ, Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ _), h⟩, ?_⟩
    intro hh; exact lt_irrefl _ (Finset.mem_filter.mp hh).2
  · intro v hv
    rw [Finset.mem_filter] at hv ⊢
    exact ⟨hv.1, lt_trans h hv.2⟩

theorem lev_le_m (σ : Fin T.m) : lev T u σ ≤ T.m := by
  unfold lev
  calc _ ≤ (univ.image (T.ustar u)).card := Finset.card_filter_le _ _
    _ ≤ (univ : Finset (Fin T.m)).card := Finset.card_image_le
    _ = T.m := by simp

theorem ustar_anc {τ σ : Fin T.m} (h : T.Anc τ σ) : T.ustar u σ ≤ T.ustar u τ := by
  induction h with
  | refl => exact le_refl _
  | tail _ hr ih =>
    obtain ⟨j, hj, rfl⟩ := hr
    exact (l41a_ustar_le_parent T u ((l41a_mem_acts T).2 hj)).trans ih

theorem lev_child {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j) :
    lev T u (T.parent j) ≤ lev T u σ :=
  lev_anti T u (l41a_ustar_le_parent T u ((l41a_mem_acts T).2 h))

theorem lev_root : lev T u T.root = 0 := by
  unfold lev
  rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  intro v hv
  obtain ⟨τ, _, rfl⟩ := Finset.mem_image.mp hv
  exact not_lt.mpr (ustar_anc T u (l41a_anc_root T τ))

theorem nA_pos (j : Fin T.k) : 0 < nA T j := by
  obtain ⟨σ, h⟩ := T.actions_nonempty j
  exact Finset.card_pos.mpr ⟨σ, (l41a_mem_acts T).2 h⟩

theorem tb_pos (j : Fin T.k) : 0 < tb T u j := by
  obtain ⟨a, ha, he⟩ := l41a_ustar_best T u j
  apply Finset.card_pos.mpr
  refine ⟨a, Finset.mem_filter.mpr ⟨ha, ?_⟩⟩
  exact le_antisymm (lev_anti T u he.ge) (lev_anti T u he.le)

theorem fac_pos (j : Fin T.k) : 0 < 1 / (nA T j : ℝ) := by
  have := nA_pos T j; positivity

theorem fac_le_one (j : Fin T.k) : 1 / (nA T j : ℝ) ≤ 1 := by
  have : (1 : ℝ) ≤ nA T j := by exact_mod_cast nA_pos T j
  rw [div_le_one (by linarith)]; exact this

theorem G_pos (l : ℕ) : 0 < G T u l := Finset.prod_pos (fun j _ => fac_pos T j)

theorem G_le_one (l : ℕ) : G T u l ≤ 1 :=
  Finset.prod_le_one (fun j _ => (fac_pos T j).le) (fun j _ => fac_le_one T j)

variable {ε}

theorem E_succ (l : ℕ) : E T u ε (l + 1) = E T u ε l * (ε * G T u l) := by
  unfold E; rw [Finset.prod_range_succ]

theorem E_pos (hε : 0 < ε) (l : ℕ) : 0 < E T u ε l :=
  Finset.prod_pos (fun μ _ => mul_pos hε (G_pos T u μ))

theorem E_succ_le (hε : 0 < ε) (hε1 : ε ≤ 1) (l : ℕ) : E T u ε (l + 1) ≤ E T u ε l := by
  rw [E_succ]
  have h1 : ε * G T u l ≤ 1 := by
    calc ε * G T u l ≤ 1 * 1 := mul_le_mul hε1 (G_le_one T u l) (G_pos T u l).le zero_le_one
      _ = 1 := by ring
  have := E_pos T u hε l
  nlinarith

theorem E_anti (hε : 0 < ε) (hε1 : ε ≤ 1) {a b : ℕ} (h : a ≤ b) : E T u ε b ≤ E T u ε a := by
  induction b, h using Nat.le_induction with
  | base => exact le_refl _
  | succ n _ ih => exact (E_succ_le T u hε hε1 n).trans ih

theorem insub_child {σ : Fin T.m} {j j' : Fin T.k} (h : T.dec σ = some j) :
    T.InSub j' σ ↔ j' = j ∨ T.InSub j' (T.parent j) := by
  constructor
  · rintro ⟨τ, hτ, ha⟩
    rcases (l41a_anc_child T h).1 ha with rfl | ha'
    · rw [h] at hτ; exact Or.inl (Option.some_injective _ hτ).symm
    · exact Or.inr ⟨τ, hτ, ha'⟩
  · rintro (rfl | ⟨τ, hτ, ha⟩)
    · exact ⟨σ, h, Relation.ReflTransGen.refl⟩
    · exact ⟨τ, hτ, (l41a_anc_child T h).2 (Or.inr ha)⟩

theorem not_insub_parent (j : Fin T.k) : ¬ T.InSub j (T.parent j) := by
  rintro ⟨τ, hτ, ha⟩
  exact l41a_not_anc_parent T ((l41a_mem_acts T).2 hτ) ha

theorem insub_lev {j : Fin T.k} {τ : Fin T.m} (h : T.InSub j τ) :
    lev T u (T.parent j) ≤ lev T u τ := by
  obtain ⟨τ0, h0, ha⟩ := h
  exact lev_anti T u ((ustar_anc T u ha).trans (l41a_ustar_le_parent T u ((l41a_mem_acts T).2 h0)))

theorem Q_root : Q T u T.root = 1 := by
  unfold Q
  apply Finset.prod_eq_one
  intro j hj
  exfalso
  obtain ⟨τ, hτ, ha⟩ := (Finset.mem_filter.mp hj).2.2
  rw [l41a_anc_root' T ha, (T.dec_eq_none_iff T.root).2 rfl] at hτ
  cases hτ

theorem Q_best {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j)
    (hl : lev T u σ = lev T u (T.parent j)) :
    Q T u σ = Q T u (T.parent j) * (1 / (nA T j : ℝ)) := by
  unfold Q
  have hset : univ.filter (fun j' => lev T u (T.parent j') = lev T u σ ∧ T.InSub j' σ) =
      insert j (univ.filter (fun j' => lev T u (T.parent j') = lev T u (T.parent j) ∧
        T.InSub j' (T.parent j))) := by
    ext j'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    rw [insub_child T h, hl]
    constructor
    · rintro ⟨h1, rfl | h2⟩
      · exact Or.inl rfl
      · exact Or.inr ⟨h1, h2⟩
    · rintro (rfl | ⟨h1, h2⟩)
      · exact ⟨rfl, Or.inl rfl⟩
      · exact ⟨h1, Or.inr h2⟩
  rw [hset, Finset.prod_insert, mul_comm]
  intro hj; exact not_insub_parent T j (Finset.mem_filter.mp hj).2.2

theorem Q_entry {σ : Fin T.m} {j : Fin T.k} (h : T.dec σ = some j)
    (hl : lev T u σ ≠ lev T u (T.parent j)) : Q T u σ = 1 := by
  unfold Q
  apply Finset.prod_eq_one
  intro j' hj'
  exfalso
  obtain ⟨h1, h2⟩ := (Finset.mem_filter.mp hj').2
  rcases (insub_child T h).1 h2 with rfl | h3
  · exact hl h1.symm
  · have := insub_lev T u h3
    have := lev_child T u h
    omega

theorem prod_sub_le {s t : Finset (Fin T.k)} (hst : t ⊆ s) :
    ∏ j ∈ s, (1 / (nA T j : ℝ)) ≤ ∏ j ∈ t, (1 / (nA T j : ℝ)) := by
  rw [← Finset.prod_sdiff hst]
  have h1 : ∏ j ∈ s \ t, (1 / (nA T j : ℝ)) ≤ 1 :=
    Finset.prod_le_one (fun j _ => (fac_pos T j).le) (fun j _ => fac_le_one T j)
  have h2 : 0 ≤ ∏ j ∈ t, (1 / (nA T j : ℝ)) := Finset.prod_nonneg (fun j _ => (fac_pos T j).le)
  nlinarith

theorem G_le_Q (σ : Fin T.m) : G T u (lev T u σ) ≤ Q T u σ := by
  unfold G Q
  apply prod_sub_le
  intro j hj
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj ⊢
  exact hj.1

theorem Q_pos (σ : Fin T.m) : 0 < Q T u σ := Finset.prod_pos (fun j _ => fac_pos T j)

theorem nA_split (j : Fin T.k) : (nA T j : ℝ) = tb T u j +
    ((T.acts j).filter (fun b => lev T u b ≠ lev T u (T.parent j))).card := by
  unfold nA tb
  exact_mod_cast (Finset.card_filter_add_card_filter_not _).symm

theorem S_nonneg (hε : 0 < ε) (j : Fin T.k) : 0 ≤ S T u ε j :=
  Finset.sum_nonneg (fun b _ => (E_pos T u hε _).le)

theorem S_le (hε : 0 < ε) (hε1 : ε ≤ 1) (j : Fin T.k) : S T u ε j ≤
    ((T.acts j).filter (fun b => lev T u b ≠ lev T u (T.parent j))).card *
      E T u ε (lev T u (T.parent j) + 1) := by
  unfold S
  rw [← nsmul_eq_mul]
  apply Finset.sum_le_card_nsmul
  intro b hb
  rw [Finset.mem_filter] at hb
  apply E_anti T u hε hε1
  have := lev_child T u ((l41a_mem_acts T).1 hb.1)
  omega

theorem main_bounds (hε : 0 < ε) (hε1 : ε ≤ 1) (σ : Fin T.m) :
    E T u ε (lev T u σ) * Q T u σ ≤ xx T u ε σ ∧ xx T u ε σ ≤ E T u ε (lev T u σ) := by
  match h : T.dec σ with
  | none =>
    have hr := (T.dec_eq_none_iff σ).1 h
    subst hr
    rw [xx_none T u ε h, Q_root, lev_root]
    simp [E]
  | some j =>
    obtain ⟨ihl, ihu⟩ := main_bounds hε hε1 (T.parent j)
    rw [xx_some T u ε h]
    split_ifs with hl
    · set y := xx T u ε (T.parent j)
      set l := lev T u (T.parent j)
      set n : ℝ := (((T.acts j).filter (fun b => lev T u b ≠ l)).card : ℝ)
      set t : ℝ := (tb T u j : ℝ)
      set N : ℝ := (nA T j : ℝ)
      have hN : N = t + n := nA_split T u j
      have ht : (1 : ℝ) ≤ t := Nat.one_le_cast.mpr (tb_pos T u j)
      have hn0 : (0 : ℝ) ≤ n := by positivity
      have hQ := Q_best T u h hl
      have hGQ := G_le_Q T u σ
      rw [hl] at hGQ
      have hEl := E_pos T u hε l
      have hQp := Q_pos T u (T.parent j)
      have hS := S_le T u hε hε1 j
      have hS0 := S_nonneg T u hε j
      have hEs : E T u ε (l + 1) ≤ y / N := by
        rw [E_succ]
        have hG1 : ε * G T u l ≤ G T u l := by
          have := G_pos T u l; nlinarith
        calc E T u ε l * (ε * G T u l) ≤ E T u ε l * G T u l :=
              mul_le_mul_of_nonneg_left hG1 hEl.le
          _ ≤ E T u ε l * Q T u σ := mul_le_mul_of_nonneg_left hGQ hEl.le
          _ = E T u ε l * Q T u (T.parent j) / N := by rw [hQ]; ring
          _ ≤ y / N := by
              apply div_le_div_of_nonneg_right ihl; rw [hN]; linarith
      have hNpos : 0 < N := by rw [hN]; linarith
      have hSy : S T u ε j ≤ n * (y / N) :=
        hS.trans (mul_le_mul_of_nonneg_left hEs hn0)
      rw [hl]
      constructor
      · rw [hQ, le_div_iff₀ (by linarith)]
        have : y - n * (y / N) = t * (y / N) := by
          field_simp; rw [hN]; ring
        have h2 : E T u ε l * (Q T u (T.parent j) * (1 / N)) * t = t * (E T u ε l * Q T u (T.parent j) / N) := by
          ring
        rw [h2]
        have h3 : E T u ε l * Q T u (T.parent j) / N ≤ y / N :=
          div_le_div_of_nonneg_right ihl hNpos.le
        nlinarith
      · rw [div_le_iff₀ (by linarith)]
        have hy0 : 0 ≤ y := le_trans (mul_nonneg hEl.le hQp.le) ihl
        nlinarith
    · rw [Q_entry T u h hl]
      simp
termination_by T.depth σ
decreasing_by exact T.depth_lt σ j h

theorem xx_flow (hε : 0 < ε) (j : Fin T.k) :
    xx T u ε (T.parent j) = ∑ σ ∈ T.acts j, xx T u ε σ := by
  rw [← Finset.sum_filter_add_sum_filter_not (T.acts j) (fun b => lev T u b = lev T u (T.parent j))]
  have h1 : ∀ b ∈ (T.acts j).filter (fun b => lev T u b = lev T u (T.parent j)),
      xx T u ε b = (xx T u ε (T.parent j) - S T u ε j) / (tb T u j : ℝ) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [xx_some T u ε ((l41a_mem_acts T).1 hb.1), if_pos hb.2]
  have h2 : ∀ b ∈ (T.acts j).filter (fun b => ¬ lev T u b = lev T u (T.parent j)),
      xx T u ε b = E T u ε (lev T u b) := by
    intro b hb
    rw [Finset.mem_filter] at hb
    rw [xx_some T u ε ((l41a_mem_acts T).1 hb.1), if_neg hb.2]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]
  have ht : (0 : ℝ) < tb T u j := by exact_mod_cast tb_pos T u j
  unfold tb at ht ⊢
  unfold S
  field_simp
  ring

theorem sum_nA_le : ∑ j : Fin T.k, nA T j ≤ T.m := by
  unfold nA
  rw [← Finset.card_biUnion]
  · calc _ ≤ (univ : Finset (Fin T.m)).card := Finset.card_le_univ _
      _ = T.m := by simp
  · intro j _ j' _ hne
    rw [Function.onFun, Finset.disjoint_left]
    intro σ h1 h2
    rw [l41a_mem_acts] at h1 h2
    rw [h1] at h2
    exact hne (Option.some_injective _ h2)

theorem prod_all_ge : (1 / 2 : ℝ) ^ T.m ≤ ∏ j : Fin T.k, (1 / (nA T j : ℝ)) := by
  have h1 : ∀ j ∈ (univ : Finset (Fin T.k)), (1 / 2 : ℝ) ^ (nA T j) ≤ 1 / (nA T j : ℝ) := by
    intro j _
    have hn := nA_pos T j
    have h2 : (nA T j : ℝ) ≤ 2 ^ (nA T j) := by exact_mod_cast (Nat.lt_two_pow_self).le
    rw [one_div_pow, one_div_le_one_div (by positivity) (by exact_mod_cast hn)]
    exact h2
  calc (1 / 2 : ℝ) ^ T.m ≤ (1 / 2 : ℝ) ^ (∑ j : Fin T.k, nA T j) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (sum_nA_le T)
    _ = ∏ j : Fin T.k, (1 / 2 : ℝ) ^ (nA T j) := by rw [Finset.prod_pow_eq_pow_sum]
    _ ≤ ∏ j : Fin T.k, (1 / (nA T j : ℝ)) :=
        Finset.prod_le_prod (fun j _ => by positivity) h1

theorem prod_G_ge (l : ℕ) : ∏ j : Fin T.k, (1 / (nA T j : ℝ)) ≤ ∏ μ ∈ range (l + 1), G T u μ := by
  unfold G
  rw [← Finset.prod_biUnion]
  · apply prod_sub_le
    intro j _; exact Finset.mem_univ _
  · intro a _ b _ hab
    rw [Function.onFun, Finset.disjoint_left]
    intro j h1 h2
    rw [Finset.mem_filter] at h1 h2
    exact hab (h1.2.symm.trans h2.2)

theorem EG_eq (l : ℕ) : E T u ε l * G T u l = ε ^ l * ∏ μ ∈ range (l + 1), G T u μ := by
  unfold E
  rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range, Finset.prod_range_succ]
  ring

theorem lp4_feasible (hε : 0 < ε) (hε1 : ε ≤ 1) : T.IsSeqProperBRFloor u ε (xx T u ε) := by
  have hb := main_bounds T u hε hε1
  have hlow : ∀ σ, E T u ε (lev T u σ) * G T u (lev T u σ) ≤ xx T u ε σ := fun σ =>
    (mul_le_mul_of_nonneg_left (G_le_Q T u σ) (E_pos T u hε _).le).trans (hb σ).1
  refine ⟨⟨xx_none T u ε ((T.dec_eq_none_iff _).2 rfl), fun j => xx_flow T u hε j, fun σ => ?_⟩,
    fun σ => ?_, fun σ σ' hlt => ?_⟩
  · exact le_trans (mul_nonneg (E_pos T u hε _).le (G_pos T u _).le) (hlow σ)
  · refine le_trans ?_ (hlow σ)
    rw [EG_eq]
    have h1 : ε ^ T.m ≤ ε ^ (lev T u σ) := pow_le_pow_of_le_one hε.le hε1 (lev_le_m T u σ)
    have h2 := (prod_all_ge T).trans (prod_G_ge T u (lev T u σ))
    rw [div_pow, div_eq_mul_one_div (ε ^ T.m), ← one_div_pow]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  · have hl := lev_lt T u hlt
    have hE := E_anti T u hε hε1 (show lev T u σ' + 1 ≤ lev T u σ by omega)
    calc xx T u ε σ ≤ E T u ε (lev T u σ) := (hb σ).2
      _ ≤ E T u ε (lev T u σ' + 1) := hE
      _ = ε * (E T u ε (lev T u σ') * G T u (lev T u σ')) := by rw [E_succ]; ring
      _ ≤ ε * xx T u ε σ' := mul_le_mul_of_nonneg_left (hlow σ') hε.le

end

end LP4
end ProperEqExtensive

theorem ProperEqExtensive.LP4.lp4_feasible_exists (T : ProperEqExtensive.TFDP) (u : Fin T.m → ℝ) (ε : ℝ)
    (hε : 0 < ε) (hε1 : ε ≤ 1) : ∃ x, T.IsSeqProperBRFloor u ε x :=
  ⟨_, ProperEqExtensive.LP4.lp4_feasible T u hε hε1⟩


theorem solution (T : ProperEqExtensive.TFDP) (u : Fin T.m → ℝ) (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) :
    ∃ x : Fin T.m → ℝ, T.IsSeqProperBRFloor u ε x :=
  ProperEqExtensive.LP4.lp4_feasible_exists T u ε hε hε1
