-- Prove2me | solution 1 for CityCBC.ecbc_main
-- status  : ACCEPTED   (prove)
-- author  : @axhoover
-- created : 2026-12-01T00:51:20.92541+00:00
-- url     : https://prove2.me/submissions/8ab8135d-2d3b-457f-8790-ff5c41e5c274

import Mathlib
import Definitions.hex_9a.hex_8b.Def_CityCBC

-- ===== Basic =====


namespace CityCBC

open Finset

section Prob
variable {Ω : Type*} [Fintype Ω]

lemma prob_def (P : Ω → Prop) [DecidablePred P] :
    prob P = ((univ.filter P).card : ℝ) / (Fintype.card Ω : ℝ) := by
  unfold prob; congr 3; ext; simp

lemma prob_nonneg (P : Ω → Prop) : 0 ≤ prob P := by
  classical
  rw [prob_def]; positivity

lemma prob_le_one (P : Ω → Prop) : prob P ≤ 1 := by
  classical
  rw [prob_def]
  rcases Nat.eq_zero_or_pos (Fintype.card Ω) with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast (card_filter_le _ _).trans (by simp)

lemma prob_mono {P Q : Ω → Prop} (h : ∀ ω, P ω → Q ω) : prob P ≤ prob Q := by
  classical
  rw [prob_def, prob_def]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact_mod_cast card_le_card (monotone_filter_right _ (fun ω _ hp => h ω hp))

lemma prob_congr {P Q : Ω → Prop} (h : ∀ ω, P ω ↔ Q ω) : prob P = prob Q := by
  have : P = Q := funext fun ω => propext (h ω)
  rw [this]

lemma prob_not [Nonempty Ω] (P : Ω → Prop) : prob (fun ω => ¬ P ω) = 1 - prob P := by
  classical
  rw [prob_def, prob_def, eq_sub_iff_add_eq, ← add_div, div_eq_one_iff_eq (by positivity)]
  have := card_filter_add_card_filter_not (s := (univ : Finset Ω)) P
  rw [card_univ] at this
  rw [add_comm]; exact_mod_cast this

/-- Splitting an event along the values of a map into a finite set. -/
lemma prob_eq_sum {β : Type*} [DecidableEq β] (P : Ω → Prop) (f : Ω → β)
    (s : Finset β) (hs : ∀ ω, P ω → f ω ∈ s) :
    prob P = ∑ b ∈ s, prob (fun ω => P ω ∧ f ω = b) := by
  classical
  rw [prob_def]
  simp_rw [prob_def, ← sum_div]
  congr 1
  rw [card_eq_sum_card_fiberwise (f := f) (t := s) (fun ω hω => hs ω (by simpa using hω))]
  push_cast
  refine sum_congr rfl fun b _ => ?_
  congr 2; ext ω; simp

lemma sum_prob_le {β : Type*} [DecidableEq β] (P : Ω → Prop) (f : Ω → β) (s : Finset β) :
    ∑ b ∈ s, prob (fun ω => P ω ∧ f ω = b) ≤ prob P := by
  classical
  rw [prob_eq_sum (fun ω => P ω) (fun ω => if f ω ∈ s then some (f ω) else none)
    (s.image some ∪ {none}) (by intro ω _; split_ifs with h <;> simp [h])]
  rw [sum_union (by simp), sum_image (by simp)]
  refine le_add_of_le_of_nonneg (sum_le_sum fun b hb => le_of_eq ?_) (sum_nonneg fun _ _ => prob_nonneg _)
  apply prob_congr; intro ω
  constructor
  · rintro ⟨h1, rfl⟩; simp [h1, hb]
  · rintro ⟨h1, h2⟩; split_ifs at h2 with h <;> simp_all

end Prob

namespace OComp
variable {X Y α : Type}

/-- Running `c` against any oracle consistent with a transcript of `c` reproduces it. -/
lemma transcript_eq_iff (c : OComp X Y α) (O O' : X → Y) :
    c.transcript O = c.transcript O' ↔ ∀ p ∈ c.transcript O', O p.1 = p.2 := by
  induction c with
  | ret a => simp [transcript]
  | query x k ih =>
    simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and, List.mem_cons,
      forall_eq_or_imp]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1] at h2
      exact (ih _).1 h2
    · rintro ⟨h1, h2⟩
      refine ⟨h1, ?_⟩
      rw [h1]; exact (ih _).2 h2

lemma eval_eq_of_transcript_eq (c : OComp X Y α) (O O' : X → Y)
    (h : c.transcript O = c.transcript O') : c.eval O = c.eval O' := by
  induction c with
  | ret a => rfl
  | query x k ih =>
    simp only [transcript, List.cons.injEq, Prod.mk.injEq, true_and] at h
    obtain ⟨h1, h2⟩ := h
    simp only [eval]
    rw [h1] at h2 ⊢
    exact ih _ h2

end OComp

/-- The H-coefficient lemma. -/
theorem hcoeff {X Y Ω₁ Ω₂ : Type} [Fintype Ω₁] [Fintype Ω₂] [Nonempty Ω₁] [Nonempty Ω₂]
    (D : Dist X Y) (O₁ : Ω₁ → X → Y) (O₂ : Ω₂ → X → Y) (good : List (X × Y) → Prop)
    (ε₁ ε₂ : ℝ) (hε₁ : 0 ≤ ε₁)
    (hgood : ∀ ω₂ : Ω₂, good (D.transcript (O₂ ω₂)) →
      (1 - ε₁) * prob (fun ω : Ω₂ => ∀ p ∈ D.transcript (O₂ ω₂), O₂ ω p.1 = p.2)
        ≤ prob (fun ω : Ω₁ => ∀ p ∈ D.transcript (O₂ ω₂), O₁ ω p.1 = p.2))
    (hbad : prob (fun ω : Ω₂ => ¬ good (D.transcript (O₂ ω))) ≤ ε₂) :
    adv D O₁ O₂ ≤ ε₁ + ε₂ := by
  classical
  -- one-sided bound for each output value
  have key : ∀ b : Bool, prob (fun ω => D.eval (O₂ ω) = b) - prob (fun ω => D.eval (O₁ ω) = b)
      ≤ ε₁ + ε₂ := by
    intro b
    set S := (univ.filter (fun ω => D.eval (O₂ ω) = b)).image (fun ω => D.transcript (O₂ ω))
      with hS
    have hmem : ∀ τ ∈ S, ∃ ω₂, D.transcript (O₂ ω₂) = τ ∧ D.eval (O₂ ω₂) = b := by
      intro τ hτ; simp only [hS, mem_image, mem_filter, mem_univ, true_and] at hτ
      obtain ⟨ω, h1, h2⟩ := hτ; exact ⟨ω, h2, h1⟩
    have h2 : prob (fun ω => D.eval (O₂ ω) = b)
        = ∑ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ) :=
      prob_eq_sum _ (fun ω => D.transcript (O₂ ω)) S (fun ω h => by
        simp only [hS, mem_image, mem_filter, mem_univ, true_and]; exact ⟨ω, h, rfl⟩)
    have h1 : ∑ τ ∈ S, prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        ≤ prob (fun ω => D.eval (O₁ ω) = b) := sum_prob_le _ _ _
    -- per-transcript probabilities
    have p2eq : ∀ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
        = prob (fun ω : Ω₂ => ∀ p ∈ τ, O₂ ω p.1 = p.2) := by
      intro τ hτ
      obtain ⟨ω₂, rfl, hb⟩ := hmem τ hτ
      apply prob_congr; intro ω
      rw [← OComp.transcript_eq_iff]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(OComp.eval_eq_of_transcript_eq _ _ _ h).trans hb, h⟩
    have p1eq : ∀ τ ∈ S, prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        = prob (fun ω : Ω₁ => ∀ p ∈ τ, O₁ ω p.1 = p.2) := by
      intro τ hτ
      obtain ⟨ω₂, rfl, hb⟩ := hmem τ hτ
      apply prob_congr; intro ω
      rw [← OComp.transcript_eq_iff]
      constructor
      · exact fun h => h.2
      · intro h; exact ⟨(OComp.eval_eq_of_transcript_eq _ _ _ h).trans hb, h⟩
    -- bad part
    have hbadS : ∑ τ ∈ S, (if good τ then 0 else
        prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)) ≤ ε₂ := by
      refine le_trans ?_ hbad
      calc _ = ∑ τ ∈ S, prob (fun ω => (D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω)))
                ∧ D.transcript (O₂ ω) = τ) := by
              refine sum_congr rfl fun τ _ => ?_
              split_ifs with hg
              · symm
                have : ∀ ω, ¬ ((D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω)))
                    ∧ D.transcript (O₂ ω) = τ) := by
                  rintro ω ⟨⟨_, hn⟩, rfl⟩; exact hn hg
                rw [prob_def]; simp [this]
              · apply prob_congr; intro ω
                constructor
                · rintro ⟨h1, rfl⟩; exact ⟨⟨h1, hg⟩, rfl⟩
                · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
        _ ≤ prob (fun ω => D.eval (O₂ ω) = b ∧ ¬ good (D.transcript (O₂ ω))) := sum_prob_le _ _ _
        _ ≤ _ := prob_mono fun ω h => h.2
    have hgoodS : ∀ τ ∈ S,
        prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          - prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)
        ≤ ε₁ * prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          + (if good τ then 0 else
              prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)) := by
      intro τ hτ
      rw [p1eq τ hτ, p2eq τ hτ]
      have hp1 := prob_nonneg (fun ω : Ω₁ => ∀ p ∈ τ, O₁ ω p.1 = p.2)
      have hp2 := prob_nonneg (fun ω : Ω₂ => ∀ p ∈ τ, O₂ ω p.1 = p.2)
      split_ifs with hg
      · obtain ⟨ω₂, rfl, _⟩ := hmem τ hτ
        have := hgood ω₂ hg
        linarith
      · nlinarith
    have hsum2 : ∑ τ ∈ S, prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ) ≤ 1 :=
      h2 ▸ prob_le_one _
    calc prob (fun ω => D.eval (O₂ ω) = b) - prob (fun ω => D.eval (O₁ ω) = b)
        ≤ ∑ τ ∈ S, (prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          - prob (fun ω => D.eval (O₁ ω) = b ∧ D.transcript (O₁ ω) = τ)) := by
          rw [sum_sub_distrib, h2]; linarith
      _ ≤ ∑ τ ∈ S, (ε₁ * prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ)
          + (if good τ then 0 else
              prob (fun ω => D.eval (O₂ ω) = b ∧ D.transcript (O₂ ω) = τ))) :=
          sum_le_sum hgoodS
      _ ≤ ε₁ * 1 + ε₂ := by
          rw [sum_add_distrib, ← mul_sum]
          exact add_le_add (mul_le_mul_of_nonneg_left hsum2 hε₁) hbadS
      _ = ε₁ + ε₂ := by ring
  have ht := key true
  have hf := key false
  have e1 : prob (fun ω => D.eval (O₁ ω) = false) = 1 - prob (fun ω => D.eval (O₁ ω) = true) := by
    rw [← prob_not]; exact prob_congr fun ω => by simp
  have e2 : prob (fun ω => D.eval (O₂ ω) = false) = 1 - prob (fun ω => D.eval (O₂ ω) = true) := by
    rw [← prob_not]; exact prob_congr fun ω => by simp
  unfold adv
  rw [abs_le]
  constructor <;> linarith

end CityCBC

-- ===== Fresh =====

namespace CityCBC
open Finset

section Fresh
variable {X Y : Type} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [AddCommGroup Y]

/-- Fresh-point lemma: if the event `E`, the point `z` and the target `s` depend only on
`f` restricted to `Q f`, and on `E` the point `z f` lies outside `Q f`, then `f (z f) = s f`
has conditional probability exactly `1/|Y|`. -/
lemma fresh_card (E : (X → Y) → Prop) [DecidablePred E] (Q : (X → Y) → Set X)
    (z : (X → Y) → X) (s : (X → Y) → Y)
    (hz : ∀ f, E f → z f ∉ Q f)
    (hloc : ∀ f g, E f → (∀ a ∈ Q f, g a = f a) → E g ∧ z g = z f ∧ s g = s f) :
    (univ.filter E).card = Fintype.card Y * (univ.filter (fun f => E f ∧ f (z f) = s f)).card := by
  classical
  set A : Y → Finset (X → Y) := fun c => univ.filter (fun f => E f ∧ f (z f) = s f + c) with hA
  have hφ : ∀ c f, E f → let g := Function.update f (z f) (f (z f) + c);
      E g ∧ z g = z f ∧ s g = s f ∧ g (z g) = f (z f) + c := by
    intro c f hf
    have hag : ∀ a ∈ Q f, Function.update f (z f) (f (z f) + c) a = f a := by
      intro a ha
      have : a ≠ z f := fun h => hz f hf (h ▸ ha)
      simp [Function.update_of_ne this]
    obtain ⟨h1, h2, h3⟩ := hloc f _ hf hag
    refine ⟨h1, h2, h3, ?_⟩
    rw [h2]; simp
  have hcard : ∀ c, (A c).card = (A 0).card := by
    intro c
    refine Finset.card_nbij' (fun f => Function.update f (z f) (f (z f) - c))
      (fun f => Function.update f (z f) (f (z f) + c)) ?_ ?_ ?_ ?_
    · intro f hf
      simp only [hA, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hφ (-c) f hf.1
      simp only [← sub_eq_add_neg] at h1 h2 h3 h4
      refine ⟨h1, ?_⟩
      rw [h4, h3, hf.2]; abel
    · intro f hf
      simp only [hA, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf ⊢
      obtain ⟨h1, h2, h3, h4⟩ := hφ c f hf.1
      refine ⟨h1, ?_⟩
      rw [h4, h3, hf.2, add_zero]
    · intro f hf
      simp only [hA, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
      obtain ⟨_, h2, _, h4⟩ := hφ (-c) f hf.1
      simp only [← sub_eq_add_neg] at h2 h4
      simp only
      rw [h2]; simp
    · intro f hf
      simp only [hA, coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hf
      obtain ⟨_, h2, _, h4⟩ := hφ c f hf.1
      simp only
      rw [h2]; simp
  have hsum : (univ.filter E).card = ∑ c : Y, (A c).card := by
    rw [card_eq_sum_card_fiberwise (f := fun f => f (z f) - s f) (t := univ) (by simp)]
    refine sum_congr rfl fun c _ => ?_
    congr 1; ext f
    simp only [hA, mem_filter, mem_univ, true_and]
    constructor
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [← h2]; abel⟩
    · rintro ⟨h1, h2⟩; exact ⟨h1, by rw [h2]; abel⟩
  rw [hsum, sum_congr rfl fun c _ => hcard c, sum_const, card_univ, smul_eq_mul]
  simp [hA]

lemma fresh_prob (E : (X → Y) → Prop) (Q : (X → Y) → Set X)
    (z : (X → Y) → X) (s : (X → Y) → Y)
    (hz : ∀ f, E f → z f ∉ Q f)
    (hloc : ∀ f g, E f → (∀ a ∈ Q f, g a = f a) → E g ∧ z g = z f ∧ s g = s f) :
    prob (fun f => E f ∧ f (z f) = s f) = prob E / Fintype.card Y := by
  classical
  rw [prob_def, prob_def, fresh_card E Q z s hz hloc]
  have : (0 : ℝ) < Fintype.card Y := by
    have : Nonempty Y := ⟨0⟩
    exact_mod_cast Fintype.card_pos
  push_cast
  field_simp

/-- A uniform function takes prescribed values at distinct points with probability
`(1/|Y|)^k`. -/
lemma prob_match (τ : List (X × Y)) (hτ : (τ.map Prod.fst).Nodup) :
    prob (fun f : X → Y => ∀ p ∈ τ, f p.1 = p.2) = (1 / (Fintype.card Y : ℝ)) ^ τ.length := by
  induction τ with
  | nil =>
    simp only [List.not_mem_nil, false_imp_iff, imp_true_iff, List.length_nil, pow_zero]
    classical
    rw [prob_def]; simp
  | cons p τ ih =>
    rw [List.map_cons, List.nodup_cons] at hτ
    have := fresh_prob (fun f : X → Y => ∀ p ∈ τ, f p.1 = p.2) (fun _ => {a | a ∈ τ.map Prod.fst})
      (fun _ => p.1) (fun _ => p.2) (fun _ _ => hτ.1)
      (fun f g hf hg => ⟨fun r hr => by
        rw [hg r.1 (List.mem_map_of_mem hr)]; exact hf r hr, rfl, rfl⟩)
    rw [List.length_cons, pow_succ, ← ih hτ.2, ← div_eq_mul_one_div, ← this]
    apply prob_congr; intro f
    simp only [List.mem_cons, forall_eq_or_imp]
    tauto

end Fresh

end CityCBC

-- ===== Chain =====

namespace CityCBC
open Finset

variable {G : Type} [AddCommGroup G]

@[simp] lemma cbc_nil (π : G → G) : cbc π [] = 0 := rfl

@[simp] lemma cbc_concat (π : G → G) (l : List G) (x : G) :
    cbc π (l ++ [x]) = π (cbc π l + x) := by
  simp [cbc, List.foldl_append]

@[simp] lemma cbcIn_concat (π : G → G) (l : List G) (x : G) :
    cbcIn π (l ++ [x]) = cbc π l + x := by
  simp [cbcIn]

lemma cbc_eq (π : G → G) {l : List G} (h : l ≠ []) : cbc π l = π (cbcIn π l) := by
  rw [← List.dropLast_append_getLast h]; simp

/-- Locality of CBC: if `π'` agrees with `π` on the block-function inputs of the nonempty
prefixes of `L`, then all those inputs and the value on `L` agree. -/
lemma agree (π π' : G → G) (L : List G)
    (h : ∀ a, a <+: L → a ≠ [] → π' (cbcIn π a) = π (cbcIn π a)) :
    (∀ a, a <+: L → cbcIn π' a = cbcIn π a) ∧ cbc π' L = cbc π L := by
  induction L using List.reverseRecOn with
  | nil =>
    refine ⟨fun a ha => ?_, rfl⟩
    rw [List.prefix_nil] at ha; subst ha; rfl
  | append_singleton L x ih =>
    have ih' := ih fun a ha hne => h a (ha.trans (List.prefix_append _ _)) hne
    have hin : cbcIn π' (L ++ [x]) = cbcIn π (L ++ [x]) := by simp [ih'.2]
    refine ⟨fun a ha => ?_, ?_⟩
    · rcases (List.prefix_concat_iff).1 ha with h1 | h1
      · subst h1; exact hin
      · exact ih'.1 a h1
    · rw [cbc_eq π' (by simp), cbc_eq π (by simp), hin]
      exact h _ (List.prefix_refl _) (by simp)

lemma mem_nodes [DecidableEq G] {S : Finset (List G)} {u : List G} :
    u ∈ nodes S ↔ u ≠ [] ∧ ∃ m ∈ S, u <+: m := by
  simp only [nodes, mem_biUnion, List.mem_toFinset, List.mem_filter, List.mem_inits,
    decide_eq_true_eq]
  constructor
  · rintro ⟨m, hm, h1, h2⟩; exact ⟨h2, m, hm, h1⟩
  · rintro ⟨h2, m, hm, h1⟩; exact ⟨m, hm, h1, h2⟩

lemma nodes_prefix [DecidableEq G] {S : Finset (List G)} {u a : List G} (hu : u ∈ nodes S)
    (ha : a <+: u) (hne : a ≠ []) : a ∈ nodes S := by
  rw [mem_nodes] at hu ⊢
  obtain ⟨_, m, hm, hum⟩ := hu
  exact ⟨hne, m, hm, ha.trans hum⟩

end CityCBC

-- ===== Coll =====

namespace CityCBC
open Finset

set_option linter.unusedSectionVars false
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- The minimal-collision event for the pair `(u, v)`. -/
def MinColl (V : Finset (List G)) (ρ : G → G) (u v : List G) : Prop :=
  cbcIn ρ u = cbcIn ρ v ∧ ∀ a ∈ V, ∀ b ∈ V, a ≠ b →
    max a.length b.length < max u.length v.length → cbcIn ρ a ≠ cbcIn ρ b

lemma minColl_symm (V : Finset (List G)) (ρ : G → G) (u v : List G) :
    MinColl V ρ u v ↔ MinColl V ρ v u := by
  unfold MinColl; rw [max_comm v.length]; constructor <;> exact fun h => ⟨h.1.symm, h.2⟩

lemma exists_minColl (V : Finset (List G)) (ρ : G → G) :
    ∀ n, ∀ u ∈ V, ∀ v ∈ V, u ≠ v → cbcIn ρ u = cbcIn ρ v → max u.length v.length = n →
      ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ MinColl V ρ u v := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro u hu v hv hne heq hn
    by_cases hmin : MinColl V ρ u v
    · exact ⟨u, hu, v, hv, hne, hmin⟩
    · simp only [MinColl, heq, true_and, not_forall, not_not] at hmin
      obtain ⟨a, ha, b, hb, hab, hlt, heq'⟩ := hmin
      exact ih _ (hn ▸ hlt) a ha b hb hab heq' rfl

lemma length_dropLast_lt {l : List G} (h : l ≠ []) : l.dropLast.length < l.length := by
  rw [List.length_dropLast]; have := List.length_pos_of_ne_nil h; omega

open Classical in
/-- The key per-pair bound. -/
lemma minColl_card (S : Finset (List G)) (u v : List G) (hu : u ∈ nodes S) (hv : v ∈ nodes S)
    (huv : u ≠ v) :
    (univ.filter (fun ρ : G → G => MinColl (nodes S) ρ u v)).card * Fintype.card G
      ≤ Fintype.card (G → G) := by
  classical
  have hu0 : u ≠ [] := (mem_nodes.1 hu).1
  have hv0 : v ≠ [] := (mem_nodes.1 hv).1
  -- symmetric reduction
  suffices H : ∀ u v : List G, u ∈ nodes S → v ∈ nodes S → u ≠ v →
      v.dropLast.length ≤ u.dropLast.length →
      (univ.filter (fun ρ : G → G => MinColl (nodes S) ρ u v)).card * Fintype.card G
        ≤ Fintype.card (G → G) by
    rcases le_total v.dropLast.length u.dropLast.length with h | h
    · exact H u v hu hv huv h
    · have := H v u hv hu (Ne.symm huv) h
      simpa only [minColl_symm (nodes S) _ v u] using this
  clear hu hv huv hu0 hv0 u v
  intro u v hu hv huv hlen
  have hu0 : u ≠ [] := (mem_nodes.1 hu).1
  have hv0 : v ≠ [] := (mem_nodes.1 hv).1
  set p := u.dropLast with hp
  set p' := v.dropLast with hp'
  set lu := u.getLast hu0
  set lv := v.getLast hv0
  have hu' : u = p ++ [lu] := (List.dropLast_append_getLast hu0).symm
  have hv' : v = p' ++ [lv] := (List.dropLast_append_getLast hv0).symm
  by_cases hpp : p = p'
  · -- same parent: no collision possible
    have hl : lu ≠ lv := by
      intro h; apply huv; rw [hu', hv', hpp, h]
    have : univ.filter (fun ρ : G → G => MinColl (nodes S) ρ u v) = ∅ := by
      rw [filter_eq_empty_iff]
      intro ρ _ hm
      have := hm.1
      rw [hu', hv', cbcIn_concat, cbcIn_concat, hpp] at this
      exact hl (add_left_cancel this)
    simp [this]
  have hp0 : p ≠ [] := by
    intro h; apply hpp; rw [h]; rw [h] at hlen
    exact (List.length_eq_zero_iff.1 (by simpa using hlen)).symm
  -- the set of earlier nodes
  let A : List (List G) := (p.dropLast.inits ++ p'.inits).filter (fun a => a ≠ [])
  have hA : ∀ a ∈ A, a ≠ [] ∧ (a <+: p.dropLast ∨ a <+: p') := by
    intro a ha
    simp only [A, List.mem_filter, List.mem_append, List.mem_inits, decide_eq_true_eq] at ha
    exact ⟨ha.2, ha.1⟩
  let E : (G → G) → Prop := fun ρ => ∀ a ∈ A, cbcIn ρ a ≠ cbcIn ρ p
  let Q : (G → G) → Set G := fun ρ => {x | ∃ a ∈ A, x = cbcIn ρ a}
  let z : (G → G) → G := fun ρ => cbcIn ρ p
  let s : (G → G) → G := fun ρ => cbc ρ p' + lv - lu
  have hz : ∀ ρ, E ρ → z ρ ∉ Q ρ := by
    rintro ρ hE ⟨a, ha, hx⟩; exact hE a ha hx.symm
  have hloc : ∀ ρ ρ', E ρ → (∀ a ∈ Q ρ, ρ' a = ρ a) → E ρ' ∧ z ρ' = z ρ ∧ s ρ' = s ρ := by
    intro ρ ρ' hE hag
    have h1 := agree ρ ρ' p.dropLast fun a ha hne =>
      hag _ ⟨a, by simp [A, List.mem_inits, ha, hne], rfl⟩
    have h2 := agree ρ ρ' p' fun a ha hne =>
      hag _ ⟨a, by simp [A, List.mem_inits, ha, hne], rfl⟩
    have hzp : z ρ' = z ρ := by
      simp only [z, cbcIn]; rw [h1.2]
    have hA' : ∀ a ∈ A, cbcIn ρ' a = cbcIn ρ a := by
      intro a ha
      rcases (hA a ha).2 with h | h
      · exact h1.1 a h
      · exact h2.1 a h
    refine ⟨fun a ha => ?_, hzp, ?_⟩
    · rw [hA' a ha]; show cbcIn ρ a ≠ z ρ'; rw [hzp]; exact hE a ha
    · simp only [s, h2.2]
  have hcard := fresh_card E Q z s hz hloc
  have hsub : univ.filter (fun ρ : G → G => MinColl (nodes S) ρ u v)
      ⊆ univ.filter (fun ρ => E ρ ∧ ρ (z ρ) = s ρ) := by
    intro ρ hρ
    simp only [mem_filter, mem_univ, true_and] at hρ ⊢
    obtain ⟨heq, hmin⟩ := hρ
    have hpS : p ∈ nodes S := nodes_prefix hu (List.dropLast_prefix u) hp0
    have hlenu : p.length < u.length := length_dropLast_lt hu0
    have hlenv : p'.length < v.length := length_dropLast_lt hv0
    refine ⟨fun a ha => ?_, ?_⟩
    · obtain ⟨hne, hpre⟩ := hA a ha
      have haS : a ∈ nodes S := by
        rcases hpre with h | h
        · exact nodes_prefix hpS (h.trans (List.dropLast_prefix p)) hne
        · exact nodes_prefix hv (h.trans (List.dropLast_prefix v)) hne
      have hal : a.length ≤ p.length := by
        rcases hpre with h | h
        · have := h.length_le; have := List.length_dropLast (xs := p); omega
        · exact h.length_le.trans hlen
      have hap : a ≠ p := by
        rintro rfl
        rcases hpre with h | h
        · have := h.length_le; have := List.length_dropLast (xs := p)
          have := List.length_pos_of_ne_nil hp0; omega
        · exact hpp (h.eq_of_length (le_antisymm h.length_le hlen))
      exact hmin a haS p hpS hap (by
        rw [max_eq_right hal]; exact lt_of_lt_of_le hlenu (le_max_left _ _))
    · have h1 : cbcIn ρ u = ρ (cbcIn ρ p) + lu := by
        rw [hu', cbcIn_concat, cbc_eq ρ hp0]
      have h2 : cbcIn ρ v = cbc ρ p' + lv := by rw [hv', cbcIn_concat]
      show ρ (cbcIn ρ p) = cbc ρ p' + lv - lu
      rw [h1, h2] at heq; rw [← heq]; abel
  calc (univ.filter (fun ρ : G → G => MinColl (nodes S) ρ u v)).card * Fintype.card G
      ≤ (univ.filter (fun ρ => E ρ ∧ ρ (z ρ) = s ρ)).card * Fintype.card G :=
        Nat.mul_le_mul_right _ (card_le_card hsub)
    _ = (univ.filter E).card := by rw [hcard, mul_comm]
    _ ≤ Fintype.card (G → G) := card_filter_le _ _

end CityCBC

namespace CityCBC
open Finset
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem collision_proof (S : Finset (List G)) :
    prob (fun ρ : G → G => ∃ u ∈ nodes S, ∃ v ∈ nodes S, u ≠ v ∧ cbcIn ρ u = cbcIn ρ v)
      ≤ ((nodes S).card : ℝ) * ((nodes S).card - 1) / (2 * Fintype.card G) := by
  classical
  set V := nodes S
  set C := univ.filter (fun ρ : G → G => ∃ u ∈ V, ∃ v ∈ V, u ≠ v ∧ cbcIn ρ u = cbcIn ρ v)
  set T := V.offDiag
  have key1 : 2 * C.card ≤ ∑ p ∈ T, (univ.filter (fun ρ : G → G => MinColl V ρ p.1 p.2)).card := by
    have e : ∑ p ∈ T, (univ.filter (fun ρ : G → G => MinColl V ρ p.1 p.2)).card
        = ∑ ρ : G → G, (T.filter (fun p => MinColl V ρ p.1 p.2)).card := by
      simp only [card_filter]
      exact sum_comm
    rw [e]
    calc 2 * C.card = ∑ ρ ∈ C, 2 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ ≤ ∑ ρ ∈ C, (T.filter (fun p => MinColl V ρ p.1 p.2)).card := by
          refine sum_le_sum fun ρ hρ => ?_
          simp only [C, mem_filter, mem_univ, true_and] at hρ
          obtain ⟨u, hu, v, hv, hne, heq⟩ := hρ
          obtain ⟨u, hu, v, hv, hne, hm⟩ := exists_minColl V ρ _ u hu v hv hne heq rfl
          have hsub : ({(u, v), (v, u)} : Finset (List G × List G))
              ⊆ T.filter (fun p => MinColl V ρ p.1 p.2) := by
            intro p hp
            simp only [mem_insert, mem_singleton] at hp
            rcases hp with rfl | rfl
            · simp [T, mem_offDiag, hu, hv, hne, hm]
            · simp [T, mem_offDiag, hu, hv, Ne.symm hne, (minColl_symm V ρ u v).1 hm]
          have h2 : ({(u, v), (v, u)} : Finset (List G × List G)).card = 2 := by
            rw [card_insert_of_notMem (by simp [hne]), card_singleton]
          exact h2 ▸ card_le_card hsub
      _ ≤ ∑ ρ : G → G, (T.filter (fun p => MinColl V ρ p.1 p.2)).card :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => Nat.zero_le _)
  have key2 : ∀ p ∈ T, (univ.filter (fun ρ : G → G => MinColl V ρ p.1 p.2)).card * Fintype.card G
      ≤ Fintype.card (G → G) := by
    intro p hp
    rw [mem_offDiag] at hp
    exact minColl_card S p.1 p.2 hp.1 hp.2.1 hp.2.2
  have hN : (0 : ℝ) < Fintype.card G := by
    have : Nonempty G := ⟨0⟩; exact_mod_cast Fintype.card_pos
  have hNN : (0 : ℝ) < Fintype.card (G → G) := by
    have : Nonempty (G → G) := ⟨id⟩; exact_mod_cast Fintype.card_pos
  have key : 2 * C.card * Fintype.card G ≤ T.card * Fintype.card (G → G) := by
    calc 2 * C.card * Fintype.card G
        ≤ (∑ p ∈ T, (univ.filter (fun ρ : G → G => MinColl V ρ p.1 p.2)).card) * Fintype.card G :=
          Nat.mul_le_mul_right _ key1
      _ = ∑ p ∈ T, (univ.filter (fun ρ : G → G => MinColl V ρ p.1 p.2)).card * Fintype.card G :=
          sum_mul _ _ _
      _ ≤ ∑ p ∈ T, Fintype.card (G → G) := sum_le_sum key2
      _ = T.card * Fintype.card (G → G) := by rw [sum_const, smul_eq_mul]
  have hT : (T.card : ℝ) = (V.card : ℝ) * (V.card - 1) := by
    simp only [T, offDiag_card]
    rw [Nat.cast_sub (Nat.le_mul_self _)]; push_cast; ring
  rw [prob_def]
  have keyR : (2 : ℝ) * C.card * Fintype.card G ≤ T.card * Fintype.card (G → G) := by
    exact_mod_cast key
  rw [div_le_div_iff₀ hNN (by positivity), ← hT]
  nlinarith

end CityCBC

-- ===== RF =====

namespace CityCBC
open Finset
set_option linter.unusedSectionVars false

section Lists
variable {B : Type}

lemma Msg.toList_injective {ℓ : ℕ} : Function.Injective (Msg.toList : Msg B ℓ → List B) := by
  rintro ⟨n, f⟩ ⟨m, g⟩ h
  simp only [Msg.toList] at h
  have := List.ofFn_inj'.1 h
  simp only [Sigma.mk.injEq] at this
  obtain ⟨h1, h2⟩ := this
  have hnm : n = m := Fin.ext h1
  subst hnm
  simp_all

@[simp] lemma Msg.length_toList {ℓ : ℕ} (x : Msg B ℓ) : x.toList.length = x.1 := by
  simp [Msg.toList]

lemma Msg.length_le {ℓ : ℕ} (x : Msg B ℓ) : x.toList.length ≤ ℓ := by
  rw [Msg.length_toList]; exact Nat.lt_succ_iff.1 x.1.2

lemma length_inits_filter (l : List B) : (l.inits.filter fun u => u ≠ []).length = l.length := by
  cases l with
  | nil => simp
  | cons a l =>
    rw [List.inits_cons, List.filter_cons]
    simp [List.filter_map, Function.comp_def]

end Lists

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma card_nodes_le (S : Finset (List G)) (ℓ : ℕ) (hS : ∀ m ∈ S, m.length ≤ ℓ) :
    (nodes S).card ≤ S.card * ℓ := by
  unfold nodes
  refine (card_biUnion_le).trans ?_
  rw [card_eq_sum_ones, sum_mul, one_mul]
  refine sum_le_sum fun m hm => ?_
  refine (List.toFinset_card_le _).trans ?_
  rw [length_inits_filter]; exact hS m hm

/-- Internal nodes: proper nonempty prefixes of members of `S`. -/
def Internal (S : Finset (List G)) (a : List G) : Prop := a ≠ [] ∧ ∃ m ∈ S, a <+: m ∧ a ≠ m

lemma internal_of_node {S : Finset (List G)} {u a : List G} (hu : u ∈ nodes S)
    (ha : a <+: u.dropLast) (hne : a ≠ []) : Internal S a := by
  obtain ⟨hu0, m, hm, hum⟩ := mem_nodes.1 hu
  refine ⟨hne, m, hm, ha.trans ((List.dropLast_prefix u).trans hum), ?_⟩
  rintro rfl
  have h1 := ha.length_le
  have h2 := hum.length_le
  have := List.length_dropLast (xs := u)
  have := List.length_pos_of_ne_nil hu0
  have := (ha.trans (List.dropLast_prefix u)).length_le
  omega

/-- If `ρ'` agrees with `ρ` on the inputs of internal nodes, every node's input agrees. -/
lemma agree_nodes {S : Finset (List G)} (ρ ρ' : G → G)
    (h : ∀ a, Internal S a → ρ' (cbcIn ρ a) = ρ (cbcIn ρ a)) :
    ∀ u ∈ nodes S, cbcIn ρ' u = cbcIn ρ u := by
  intro u hu
  have := agree ρ ρ' u.dropLast fun a ha hne => h a (internal_of_node hu ha hne)
  simp only [cbcIn, this.2]

/-- No collision among the nodes of `S`. -/
def NoColl (S : Finset (List G)) (ρ : G → G) : Prop :=
  ¬ ∃ u ∈ nodes S, ∃ v ∈ nodes S, u ≠ v ∧ cbcIn ρ u = cbcIn ρ v

/-- Without collisions, the leaves' outputs are fresh and uniform. -/
lemma prob_leaves (S : Finset (List G)) :
    ∀ τ : List (List G × G), (∀ p ∈ τ, p.1 ∈ nodes S ∧ ¬ Internal S p.1) →
      (τ.map Prod.fst).Nodup →
      prob (fun ρ : G → G => NoColl S ρ ∧ ∀ p ∈ τ, cbc ρ p.1 = p.2)
        = prob (NoColl S) * (1 / (Fintype.card G : ℝ)) ^ τ.length := by
  intro τ
  induction τ with
  | nil => intro _ _; simp
  | cons p τ ih =>
    intro hτ hnd
    rw [List.map_cons, List.nodup_cons] at hnd
    have hp := hτ p (by simp)
    have hτ' : ∀ r ∈ τ, r.1 ∈ nodes S ∧ ¬ Internal S r.1 := fun r hr => hτ r (by simp [hr])
    have hp0 : p.1 ≠ [] := (mem_nodes.1 hp.1).1
    let E : (G → G) → Prop := fun ρ => NoColl S ρ ∧ ∀ r ∈ τ, cbc ρ r.1 = r.2
    let Q : (G → G) → Set G := fun ρ =>
      {x | (∃ a, Internal S a ∧ x = cbcIn ρ a) ∨ ∃ r ∈ τ, x = cbcIn ρ r.1}
    have hz : ∀ ρ, E ρ → cbcIn ρ p.1 ∉ Q ρ := by
      rintro ρ ⟨hnc, _⟩ (⟨a, ha, hx⟩ | ⟨r, hr, hx⟩)
      · apply hnc
        have haS : a ∈ nodes S := by
          obtain ⟨hne, m, hm, ham, _⟩ := ha
          exact mem_nodes.2 ⟨hne, m, hm, ham⟩
        refine ⟨p.1, hp.1, a, haS, ?_, hx⟩
        rintro rfl; exact hp.2 ha
      · apply hnc
        refine ⟨p.1, hp.1, r.1, (hτ' r hr).1, ?_, hx⟩
        rintro h; exact hnd.1 (h ▸ List.mem_map_of_mem hr)
    have hloc : ∀ ρ ρ', E ρ → (∀ a ∈ Q ρ, ρ' a = ρ a) →
        E ρ' ∧ cbcIn ρ' p.1 = cbcIn ρ p.1 ∧ p.2 = p.2 := by
      intro ρ ρ' hE hag
      have hn := agree_nodes (S := S) ρ ρ' fun a ha => hag _ (Or.inl ⟨a, ha, rfl⟩)
      refine ⟨⟨?_, fun r hr => ?_⟩, hn _ hp.1, rfl⟩
      · rintro ⟨u, hu, v, hv, huv, heq⟩
        exact hE.1 ⟨u, hu, v, hv, huv, by rw [← hn u hu, ← hn v hv]; exact heq⟩
      · have hr0 : r.1 ≠ [] := (mem_nodes.1 (hτ' r hr).1).1
        rw [cbc_eq ρ' hr0, hn _ (hτ' r hr).1, hag _ (Or.inr ⟨r, hr, rfl⟩), ← cbc_eq ρ hr0]
        exact hE.2 r hr
    have := fresh_prob E Q (fun ρ => cbcIn ρ p.1) (fun _ => p.2) hz hloc
    rw [List.length_cons, pow_succ, ← mul_assoc, ← ih hτ' hnd.2, ← div_eq_mul_one_div, ← this]
    apply prob_congr; intro ρ
    simp only [E, List.mem_cons, forall_eq_or_imp, cbc_eq ρ hp0]
    tauto

end CityCBC

namespace CityCBC
open Finset
set_option linter.unusedSectionVars false
variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

lemma nat_bound_mono {n M : ℕ} (h : n ≤ M) :
    (n : ℝ) * ((n : ℝ) - 1) ≤ (M : ℝ) * ((M : ℝ) - 1) := by
  have h' : (n : ℝ) ≤ M := by exact_mod_cast h
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.cast_zero, zero_mul]
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp
    · have : (1 : ℝ) ≤ M := by exact_mod_cast hM
      nlinarith
  · have : (1 : ℝ) ≤ n := by exact_mod_cast hn
    nlinarith

lemma bound_nonneg (n : ℕ) : 0 ≤ (n : ℝ) * ((n : ℝ) - 1) / (2 * Fintype.card G) := by
  have := nat_bound_mono (Nat.zero_le n)
  simp only [Nat.cast_zero, zero_mul] at this
  positivity

/-- Real-world lower bound for a set of leaves of a trie: the probability that CBC over a
random function hits prescribed values on `τ` is at least `(1 - ε) |G|^{-k}` where `ε` is the
collision probability of the trie. -/
lemma real_lower (S : Finset (List G)) (τ : List (List G × G))
    (hτ : ∀ p ∈ τ, p.1 ∈ nodes S ∧ ¬ Internal S p.1) (hnd : (τ.map Prod.fst).Nodup)
    (ε : ℝ) (hε : ((nodes S).card : ℝ) * ((nodes S).card - 1) / (2 * Fintype.card G) ≤ ε) :
    (1 - ε) * (1 / (Fintype.card G : ℝ)) ^ τ.length
      ≤ prob (fun ρ : G → G => ∀ p ∈ τ, cbc ρ p.1 = p.2) := by
  have h1 := prob_leaves S τ hτ hnd
  have h2 : prob (NoColl S) = 1 - prob (fun ρ : G → G =>
      ∃ u ∈ nodes S, ∃ v ∈ nodes S, u ≠ v ∧ cbcIn ρ u = cbcIn ρ v) := by
    have : Nonempty (G → G) := ⟨id⟩
    exact prob_not _
  have h3 := collision_proof S
  calc (1 - ε) * (1 / (Fintype.card G : ℝ)) ^ τ.length
      ≤ prob (NoColl S) * (1 / (Fintype.card G : ℝ)) ^ τ.length := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        rw [h2]; linarith
    _ = _ := h1.symm
    _ ≤ _ := prob_mono fun ρ h => h.2

theorem rf_prefixFree_proof {q ℓ : ℕ} (D : Dist (Msg G ℓ) G) (hq : D.QueryBounded q)
    (hne : NonemptyQueries D) (hpf : PrefixFree D) :
    adv D (fun ρ : G → G => cbcMac ρ) (fun R : Msg G ℓ → G => R)
      ≤ ((q * ℓ : ℕ) : ℝ) * ((q * ℓ : ℕ) - 1) / (2 * Fintype.card G) := by
  classical
  have : Nonempty (G → G) := ⟨id⟩
  have : Nonempty (Msg G ℓ → G) := ⟨fun _ => 0⟩
  have key := hcoeff D (fun ρ : G → G => cbcMac ρ) (fun R : Msg G ℓ → G => R) (fun _ => True)
    (((q * ℓ : ℕ) : ℝ) * ((q * ℓ : ℕ) - 1) / (2 * Fintype.card G)) 0 (bound_nonneg _) ?_
    (by simp [prob_def])
  · simpa using key
  intro R _
  set τ := D.transcript R
  set τ' := τ.map fun p => (p.1.toList, p.2)
  set S := (τ.map fun p => p.1.toList).toFinset
  have hP := hpf R
  haveI hsym : Std.Symm fun x y : Msg G ℓ => ¬ x.toList <+: y.toList ∧ ¬ y.toList <+: x.toList :=
    ⟨fun x y h => ⟨h.2, h.1⟩⟩
  have hnd : (τ.map Prod.fst).Nodup := by
    refine hP.imp ?_
    rintro x y h rfl; exact h.1 (List.prefix_refl _)
  have hnd' : (τ'.map Prod.fst).Nodup := by
    simp only [τ', List.map_map, Function.comp_def]
    have : (τ.map fun p => p.1.toList) = (τ.map Prod.fst).map Msg.toList := by
      simp [List.map_map, Function.comp_def]
    rw [this]
    exact hnd.map Msg.toList_injective
  have hleaf : ∀ p ∈ τ', p.1 ∈ nodes S ∧ ¬ Internal S p.1 := by
    intro p hp
    simp only [τ', List.mem_map] at hp
    obtain ⟨r, hr, rfl⟩ := hp
    refine ⟨mem_nodes.2 ⟨hne R r hr, r.1.toList, ?_, List.prefix_refl _⟩, ?_⟩
    · simp only [S, List.mem_toFinset, List.mem_map]; exact ⟨r, hr, rfl⟩
    · rintro ⟨_, m, hm, hpre, hneq⟩
      simp only [S, List.mem_toFinset, List.mem_map] at hm
      obtain ⟨r', hr', rfl⟩ := hm
      have hrr : r.1 ≠ r'.1 := by rintro h; exact hneq (by rw [h])
      have := hP.forall (List.mem_map_of_mem hr) (List.mem_map_of_mem hr') hrr
      exact this.1 hpre
  have hS : S.card ≤ q := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]; exact hq R
  have hV : (nodes S).card ≤ q * ℓ := by
    refine (card_nodes_le S ℓ ?_).trans (Nat.mul_le_mul_right _ hS)
    intro m hm
    simp only [S, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨r, _, rfl⟩ := hm
    exact Msg.length_le _
  have hε : ((nodes S).card : ℝ) * ((nodes S).card - 1) / (2 * Fintype.card G)
      ≤ ((q * ℓ : ℕ) : ℝ) * ((q * ℓ : ℕ) - 1) / (2 * Fintype.card G) := by
    apply div_le_div_of_nonneg_right (nat_bound_mono hV) (by positivity)
  have hreal := real_lower S τ' hleaf hnd' _ hε
  have hideal := prob_match τ hnd
  rw [hideal]
  simp only [τ', List.length_map] at hreal
  refine hreal.trans (le_of_eq ?_)
  apply prob_congr; intro ρ
  simp only [List.mem_map, forall_exists_index, and_imp, Prod.forall, Prod.mk.injEq, cbcMac]
  constructor
  · intro h a b hab; exact h _ _ a b hab rfl rfl
  · rintro h _ _ a b hab rfl rfl; exact h a b hab

end CityCBC

-- ===== ECBC =====

namespace CityCBC
open Finset
set_option linter.unusedSectionVars false

lemma prob_prod {A B : Type} [Fintype A] [Fintype B] (P : A × B → Prop) :
    prob P = (∑ a : A, prob (fun b => P (a, b))) / Fintype.card A := by
  classical
  simp only [prob_def]
  rw [← sum_div, div_div, Fintype.card_prod, Nat.cast_mul, mul_comm (Fintype.card B : ℝ)]
  congr 1
  rw [card_filter, Fintype.sum_prod_type]
  push_cast
  refine sum_congr rfl fun a _ => ?_
  rw [card_filter]; push_cast; rfl

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

theorem ecbc_rf_proof {q ℓ : ℕ} (D : Dist (Msg G ℓ) G) (hq : D.QueryBounded q)
    (hnr : NoRepeat D) :
    adv D (fun ρ : (G → G) × (G → G) => ecbc ρ.1 ρ.2) (fun R : Msg G ℓ → G => R)
      ≤ ((q * (ℓ + 1) : ℕ) : ℝ) * ((q * (ℓ + 1) : ℕ) - 1) / (2 * Fintype.card G) := by
  classical
  have : Nonempty (G → G) := ⟨id⟩
  have : Nonempty (Msg G ℓ → G) := ⟨fun _ => 0⟩
  have key := hcoeff D (fun ρ : (G → G) × (G → G) => ecbc ρ.1 ρ.2) (fun R : Msg G ℓ → G => R)
    (fun _ => True) (((q * (ℓ + 1) : ℕ) : ℝ) * ((q * (ℓ + 1) : ℕ) - 1) / (2 * Fintype.card G)) 0
    (bound_nonneg _) ?_ (by simp [prob_def])
  · simpa using key
  intro R _
  set τ := D.transcript R
  set S := (τ.map fun p => p.1.toList ++ [0]).toFinset
  have hnd : (τ.map Prod.fst).Nodup := hnr R
  have hS : S.card ≤ q := by
    refine (List.toFinset_card_le _).trans ?_
    rw [List.length_map]; exact hq R
  have hV : (nodes S).card ≤ q * (ℓ + 1) := by
    refine (card_nodes_le S (ℓ + 1) ?_).trans (Nat.mul_le_mul_right _ hS)
    intro m hm
    simp only [S, List.mem_toFinset, List.mem_map] at hm
    obtain ⟨r, _, rfl⟩ := hm
    simp only [List.length_append, List.length_singleton]
    exact Nat.succ_le_succ (Msg.length_le _)
  have hcoll := collision_proof S
  have hε : ((nodes S).card : ℝ) * ((nodes S).card - 1) / (2 * Fintype.card G)
      ≤ ((q * (ℓ + 1) : ℕ) : ℝ) * ((q * (ℓ + 1) : ℕ) - 1) / (2 * Fintype.card G) :=
    div_le_div_of_nonneg_right (nat_bound_mono hV) (by positivity)
  have hnc : prob (NoColl S) = 1 - prob (fun ρ : G → G =>
      ∃ u ∈ nodes S, ∃ v ∈ nodes S, u ≠ v ∧ cbcIn ρ u = cbcIn ρ v) := prob_not _
  -- for a collision-free ρ₁, the CBC values of the queries are distinct
  have hdist : ∀ ρ₁ : G → G, NoColl S ρ₁ →
      ((τ.map fun p => (cbc ρ₁ p.1.toList, p.2)).map Prod.fst).Nodup := by
    intro ρ₁ hρ
    rw [List.map_map]
    have e : (Prod.fst ∘ fun p : Msg G ℓ × G => (cbc ρ₁ p.1.toList, p.2))
        = (fun x : Msg G ℓ => cbc ρ₁ x.toList) ∘ Prod.fst := rfl
    rw [e, ← List.map_map]
    refine List.Nodup.map_on ?_ hnd
    intro x hx y hy hxy
    by_contra hne
    apply hρ
    have hmem : ∀ z ∈ τ.map Prod.fst, z.toList ++ [0] ∈ nodes S := by
      intro z hz
      refine mem_nodes.2 ⟨by simp, z.toList ++ [0], ?_, List.prefix_refl _⟩
      simp only [S, List.mem_toFinset, List.mem_map]
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 hz
      exact ⟨p, hp, rfl⟩
    refine ⟨x.toList ++ [0], hmem x hx, y.toList ++ [0], hmem y hy, ?_, ?_⟩
    · intro h; apply hne
      exact Msg.toList_injective (List.append_cancel_right h)
    · simp only [cbcIn_concat, add_zero]; exact hxy
  rw [prob_match τ hnd, prob_prod]
  have hpos : (0 : ℝ) < Fintype.card (G → G) := by exact_mod_cast Fintype.card_pos
  rw [le_div_iff₀ hpos]
  calc (1 - ((q * (ℓ + 1) : ℕ) : ℝ) * ((q * (ℓ + 1) : ℕ) - 1) / (2 * Fintype.card G))
        * (1 / (Fintype.card G : ℝ)) ^ τ.length * Fintype.card (G → G)
      ≤ prob (NoColl S) * Fintype.card (G → G) * (1 / (Fintype.card G : ℝ)) ^ τ.length := by
        rw [mul_right_comm]
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        apply mul_le_mul_of_nonneg_right _ hpos.le
        rw [hnc]; linarith
    _ = ∑ ρ₁ ∈ univ.filter (NoColl S), (1 / (Fintype.card G : ℝ)) ^ τ.length := by
        rw [sum_const, nsmul_eq_mul, prob_def, div_mul_cancel₀ _ hpos.ne']
    _ = ∑ ρ₁ ∈ univ.filter (NoColl S), prob (fun ρ₂ : G → G =>
          ∀ p ∈ τ.map (fun p => (cbc ρ₁ p.1.toList, p.2)), ρ₂ p.1 = p.2) := by
        refine sum_congr rfl fun ρ₁ hρ => ?_
        rw [prob_match _ (hdist ρ₁ (mem_filter.1 hρ).2), List.length_map]
    _ ≤ ∑ ρ₁ : G → G, prob (fun ρ₂ : G → G =>
          ∀ p ∈ τ.map (fun p => (cbc ρ₁ p.1.toList, p.2)), ρ₂ p.1 = p.2) :=
        sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => prob_nonneg _)
    _ = ∑ ρ₁ : G → G, prob (fun ρ₂ : G → G =>
          ∀ p ∈ τ, ecbc (ℓ := ℓ) (ρ₁, ρ₂).1 (ρ₁, ρ₂).2 p.1 = p.2) := by
        refine sum_congr rfl fun ρ₁ _ => prob_congr fun ρ₂ => ?_
        simp only [List.mem_map, forall_exists_index, and_imp, Prod.forall, Prod.mk.injEq, ecbc]
        constructor
        · intro h a b hab; exact h _ _ a b hab rfl rfl
        · rintro h _ _ a b hab rfl rfl; exact h a b hab

end CityCBC

-- ===== Sim =====

namespace CityCBC
open Finset
set_option linter.unusedSectionVars false

namespace OComp
variable {X Y X' Y' α β : Type}

@[simp] lemma eval_bind (O : X → Y) (c : OComp X Y β) (f : β → OComp X Y α) :
    (c.bind f).eval O = (f (c.eval O)).eval O := by
  induction c with
  | ret b => rfl
  | query x k ih => exact ih (O x)

lemma transcript_bind (O : X → Y) (c : OComp X Y β) (f : β → OComp X Y α) :
    (c.bind f).transcript O = c.transcript O ++ (f (c.eval O)).transcript O := by
  induction c with
  | ret b => rfl
  | query x k ih => simp [bind, transcript, eval, ih]

lemma eval_simulate (impl : X → OComp X' Y' Y) (O : X' → Y') (c : OComp X Y α) :
    (c.simulate impl).eval O = c.eval (fun x => (impl x).eval O) := by
  induction c with
  | ret a => rfl
  | query x k ih => simp [simulate, eval, ih]

lemma length_transcript_simulate (impl : X → OComp X' Y' Y) (b : ℕ)
    (himpl : ∀ x, (impl x).QueryBounded b) (O : X' → Y') (c : OComp X Y α) :
    ((c.simulate impl).transcript O).length
      ≤ (c.transcript (fun x => (impl x).eval O)).length * b := by
  induction c with
  | ret a => simp [simulate, transcript]
  | query x k ih =>
    simp only [simulate, transcript_bind, List.length_append, transcript, List.length_cons]
    have := himpl x O
    have := ih ((impl x).eval O)
    rw [Nat.succ_mul]; omega

lemma queryBounded_simulate (impl : X → OComp X' Y' Y) (b q : ℕ)
    (himpl : ∀ x, (impl x).QueryBounded b) (c : OComp X Y α) (hc : c.QueryBounded q) :
    (c.simulate impl).QueryBounded (q * b) := fun O =>
  (length_transcript_simulate impl b himpl O c).trans (Nat.mul_le_mul_right _ (hc _))

end OComp

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- CBC as an oracle program: queries `tag (y + x)` for each block. -/
def cbcProg {Z : Type} (tag : G → Z) : G → List G → OComp Z G G
  | y, [] => .ret y
  | y, x :: l => .query (tag (y + x)) fun y' => cbcProg tag y' l

lemma eval_cbcProg {Z : Type} (tag : G → Z) (O : Z → G) (y : G) (l : List G) :
    (cbcProg tag y l).eval O = l.foldl (fun y x => O (tag (y + x))) y := by
  induction l generalizing y with
  | nil => rfl
  | cons x l ih => simp [cbcProg, OComp.eval, ih]

lemma length_cbcProg {Z : Type} (tag : G → Z) (O : Z → G) (y : G) (l : List G) :
    ((cbcProg tag y l).transcript O).length = l.length := by
  induction l generalizing y with
  | nil => rfl
  | cons x l ih => simp [cbcProg, OComp.transcript, ih]

lemma abs_tri (a b c ε : ℝ) (h : |b - c| ≤ ε) : |a - c| ≤ |a - b| + ε := by
  calc |a - c| = |(a - b) + (b - c)| := by ring_nf
    _ ≤ |a - b| + |b - c| := abs_add_le _ _
    _ ≤ _ := by linarith

theorem main_proof (q ℓ : ℕ) :
    ∃ impl : Msg G ℓ → OComp G G G, (∀ x, (impl x).QueryBounded ℓ) ∧
      ∀ D : Dist (Msg G ℓ) G, D.QueryBounded q →
        (D.simulate impl).QueryBounded (q * ℓ) ∧
        (NonemptyQueries D → PrefixFree D →
          ∀ (K : Type) [Fintype K] [Nonempty K] (F : K → G → G),
            adv D (fun k => cbcMac (F k)) (fun R : Msg G ℓ → G => R)
              ≤ prfAdv F (D.simulate impl)
                + ((q * ℓ : ℕ) : ℝ) * ((q * ℓ : ℕ) - 1) / (2 * Fintype.card G)) := by
  have himpl : ∀ x : Msg G ℓ, (cbcProg id 0 x.toList).QueryBounded ℓ := fun x O => by
    rw [length_cbcProg]; exact Msg.length_le x
  have hev : ∀ (O : G → G) (x : Msg G ℓ), (cbcProg id 0 x.toList).eval O = cbcMac O x := by
    intro O x; rw [eval_cbcProg]; rfl
  refine ⟨fun x => cbcProg id 0 x.toList, himpl, fun D hq => ⟨?_, fun hne hpf K _ _ F => ?_⟩⟩
  · exact OComp.queryBounded_simulate _ ℓ q himpl D hq
  · have hrf := rf_prefixFree_proof D hq hne hpf
    unfold adv at hrf ⊢
    unfold prfAdv adv
    simp only [OComp.eval_simulate, hev]
    exact abs_tri _ _ _ _ hrf

end CityCBC

-- ===== Final =====

namespace CityCBC
open Finset
set_option linter.unusedSectionVars false

lemma prob_equiv {Ω Ω' : Type} [Fintype Ω] [Fintype Ω'] (e : Ω ≃ Ω') (P : Ω' → Prop) :
    prob (fun ω => P (e ω)) = prob P := by
  classical
  rw [prob_def, prob_def, Fintype.card_congr e]
  congr 2
  refine card_bij' (fun ω _ => e ω) (fun ω _ => e.symm ω) ?_ ?_ ?_ ?_ <;> simp

variable {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G]

/-- Functions on `Bool × G` as pairs of functions. -/
def splitEquiv : (Bool × G → G) ≃ (G → G) × (G → G) where
  toFun f := (fun z => f (false, z), fun z => f (true, z))
  invFun p bz := if bz.1 then p.2 bz.2 else p.1 bz.2
  left_inv f := by
    funext ⟨b, z⟩; cases b <;> rfl
  right_inv p := rfl

/-- ECBC as an oracle program against `twoKey`. -/
def ecbcProg (l : List G) : OComp (Bool × G) G G :=
  (cbcProg (fun z => (false, z)) 0 l).bind fun y => .query (true, y) .ret

theorem ecbc_main_proof (q ℓ : ℕ) :
    ∃ impl : Msg G ℓ → OComp (Bool × G) G G, (∀ x, (impl x).QueryBounded (ℓ + 1)) ∧
      ∀ D : Dist (Msg G ℓ) G, D.QueryBounded q →
        (D.simulate impl).QueryBounded (q * (ℓ + 1)) ∧
        (NoRepeat D →
          ∀ (K : Type) [Fintype K] [Nonempty K] (F : K → G → G),
            adv D (fun k : K × K => ecbc (F k.1) (F k.2)) (fun R : Msg G ℓ → G => R)
              ≤ prfAdv (twoKey F) (D.simulate impl)
                + ((q * (ℓ + 1) : ℕ) : ℝ) * ((q * (ℓ + 1) : ℕ) - 1) / (2 * Fintype.card G)) := by
  have himpl : ∀ x : Msg G ℓ, (ecbcProg x.toList).QueryBounded (ℓ + 1) := fun x O => by
    simp only [ecbcProg, OComp.transcript_bind, List.length_append, length_cbcProg,
      OComp.transcript, List.length_cons, List.length_nil]
    have := Msg.length_le x; omega
  have hev : ∀ (f : Bool × G → G) (x : Msg G ℓ),
      (ecbcProg x.toList).eval f = ecbc (splitEquiv f).1 (splitEquiv f).2 x := by
    intro f x
    simp only [ecbcProg, OComp.eval_bind, eval_cbcProg, OComp.eval, ecbc, cbc, splitEquiv,
      Equiv.coe_fn_mk]
  refine ⟨fun x => ecbcProg x.toList, himpl, fun D hq => ⟨?_, fun hnr K _ _ F => ?_⟩⟩
  · exact OComp.queryBounded_simulate _ (ℓ + 1) q himpl D hq
  · have hrf := ecbc_rf_proof D hq hnr
    unfold adv at hrf ⊢
    unfold prfAdv adv
    simp only [OComp.eval_simulate, hev]
    have hk : ∀ k : K × K, splitEquiv (twoKey F k) = (F k.1, F k.2) := by
      intro k; ext z <;> simp [splitEquiv, twoKey]
    simp only [hk]
    rw [prob_equiv splitEquiv (fun p : (G → G) × (G → G) =>
      D.eval (fun x => ecbc p.1 p.2 x) = true)]
    exact abs_tri _ _ _ _ hrf

/-- The length-extension distinguisher. -/
def lenExt (ℓ : ℕ) (hℓ : 2 ≤ ℓ) : Dist (Msg G ℓ) G :=
  .query ⟨⟨1, by omega⟩, ![0]⟩ fun t =>
    .query ⟨⟨2, by omega⟩, ![0, -t]⟩ fun t' => .ret (decide (t' = t))

theorem length_extension_proof (ℓ : ℕ) (hℓ : 2 ≤ ℓ) :
    ∃ D : Dist (Msg G ℓ) G, D.QueryBounded 2 ∧ NonemptyQueries D ∧ NoRepeat D ∧
      ∀ (K : Type) [Fintype K] [Nonempty K] (F : K → G → G),
        1 - 1 / (Fintype.card G : ℝ)
          ≤ adv D (fun k => cbcMac (F k)) (fun R : Msg G ℓ → G => R) := by
  classical
  refine ⟨lenExt ℓ hℓ, ?_, ?_, ?_, fun K _ _ F => ?_⟩
  · intro O; simp [lenExt, OComp.transcript]
  · intro O p hp
    simp only [lenExt, OComp.transcript, List.mem_cons, List.not_mem_nil, or_false] at hp
    rcases hp with rfl | rfl <;> simp [Msg.toList]
  · intro O
    simp only [lenExt, OComp.transcript, List.map_cons, List.map_nil, List.nodup_cons,
      List.mem_cons, List.not_mem_nil, or_false, List.nodup_nil, and_true, not_false_eq_true]
    intro h
    have := congrArg (fun m : Msg G ℓ => m.1.val) h
    simp at this
  · have hreal : prob (fun k : K => (lenExt ℓ hℓ).eval (cbcMac (F k)) = true) = 1 := by
      rw [prob_def]
      have : (univ.filter fun k : K => (lenExt ℓ hℓ).eval (cbcMac (F k)) = true) = univ := by
        ext k
        simp [lenExt, OComp.eval, cbcMac, Msg.toList, cbc]
      rw [this, card_univ, div_self]
      exact_mod_cast Fintype.card_ne_zero
    let m1 : Msg G ℓ := ⟨⟨1, by omega⟩, ![0]⟩
    have hideal : prob (fun R : Msg G ℓ → G => (lenExt ℓ hℓ).eval R = true)
        = 1 / Fintype.card G := by
      have := fresh_prob (fun _ : Msg G ℓ → G => True) (fun _ => {m1})
        (fun R => (⟨⟨2, by omega⟩, ![0, -R m1]⟩ : Msg G ℓ)) (fun R => R m1)
        (by
          intro R _ h
          have := congrArg (fun m : Msg G ℓ => m.1.val) (Set.mem_singleton_iff.1 h)
          simp [m1] at this)
        (fun R R' _ hag => by
          have h1 : R' m1 = R m1 := hag m1 rfl
          exact ⟨trivial, by rw [h1], h1⟩)
      have hT : prob (fun _ : Msg G ℓ → G => True) = 1 := by
        rw [prob_def]; simp
      rw [hT] at this
      rw [← this]
      apply prob_congr; intro R
      simp [lenExt, OComp.eval, m1]
    unfold adv
    rw [hreal, hideal]
    exact le_abs_self _

end CityCBC

open CityCBC in
/-- **ECBC with a PRF is a PRF on all messages.** There is a black-box reduction, fixed
before the block function: a subroutine `impl` that answers one message query with at
most `ℓ + 1` queries to two independent keys of `F` (the family `twoKey F`). For every
distinguisher `D` with at most `q` queries, `D.simulate impl` makes at most `q(ℓ+1)`
queries, and if `D` never repeats a query then for every keyed family `F : K → G → G`,
`Adv(D; ECBC_{F k₁, F k₂}, random function) ≤ Adv^prf_{twoKey F}(D.simulate impl)
  + q(ℓ+1) (q(ℓ+1) - 1) / (2 |G|)`. -/
theorem solution {G : Type} [AddCommGroup G] [Fintype G] [DecidableEq G] (q ℓ : ℕ) :
    ∃ impl : Msg G ℓ → OComp (Bool × G) G G, (∀ x, (impl x).QueryBounded (ℓ + 1)) ∧
      ∀ D : Dist (Msg G ℓ) G, D.QueryBounded q →
        (D.simulate impl).QueryBounded (q * (ℓ + 1)) ∧
        (NoRepeat D →
          ∀ (K : Type) [Fintype K] [Nonempty K] (F : K → G → G),
            adv D (fun k : K × K => ecbc (F k.1) (F k.2)) (fun R : Msg G ℓ → G => R)
              ≤ prfAdv (twoKey F) (D.simulate impl)
                + ((q * (ℓ + 1) : ℕ) : ℝ) * ((q * (ℓ + 1) : ℕ) - 1) / (2 * Fintype.card G)) := by
  exact CityCBC.ecbc_main_proof q ℓ

