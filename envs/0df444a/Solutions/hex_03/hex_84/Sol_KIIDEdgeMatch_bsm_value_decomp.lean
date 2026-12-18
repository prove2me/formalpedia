-- Prove2me | solution 1 for KIIDEdgeMatch.bsm_value_decomp
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-12-18T05:33:49.255823+00:00
-- url     : https://prove2.me/submissions/80d058cc-fc8f-4696-ae08-361fc40fdfed

import Mathlib
import Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation

namespace KIIDEdgeMatch
open Classical
/-! ### Expectations over arrival lists -/
namespace ExpL
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem cardE_pos (G : TypeGraph V E) : 0 < Fintype.card E := by
  have := G.nonempty; exact Fintype.card_pos

theorem expectList_zero (X : List E → ℝ) : G.expectList 0 X = X [] := by
  simp [TypeGraph.expectList, expect]

theorem expectList_succ (k : ℕ) (X : List E → ℝ) :
    G.expectList (k + 1) X =
      (1 / (Fintype.card E : ℝ)) * ∑ e : E, G.expectList k (fun K => X (e :: K)) := by
  unfold TypeGraph.expectList expect
  rw [← (Fin.consEquiv fun _ => E).sum_comp, Fintype.sum_prod_type]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (cardE_pos G).ne'
  simp only [Fin.consEquiv_apply, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
  rw [pow_succ]
  have key : ∀ a : ℝ, a / ((Fintype.card E : ℝ) ^ k * Fintype.card E) =
      1 / (Fintype.card E : ℝ) * (a / (Fintype.card E : ℝ) ^ k) := by
    intro a; field_simp
  rw [← Finset.sum_div]
  exact key _

theorem expectList_const (k : ℕ) (c : ℝ) : G.expectList k (fun _ => c) = c := by
  unfold TypeGraph.expectList expect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (cardE_pos G).ne'
  push_cast
  field_simp

theorem expectList_add (k : ℕ) (X Y : List E → ℝ) :
    G.expectList k (fun K => X K + Y K) = G.expectList k X + G.expectList k Y := by
  unfold TypeGraph.expectList expect; rw [Finset.sum_add_distrib, add_div]

theorem expectList_sub (k : ℕ) (X Y : List E → ℝ) :
    G.expectList k (fun K => X K - Y K) = G.expectList k X - G.expectList k Y := by
  unfold TypeGraph.expectList expect; rw [Finset.sum_sub_distrib, sub_div]

theorem expectList_mul_const (k : ℕ) (c : ℝ) (X : List E → ℝ) :
    G.expectList k (fun K => c * X K) = c * G.expectList k X := by
  unfold TypeGraph.expectList expect; rw [← Finset.mul_sum, mul_div_assoc]

theorem expectList_sum {ι : Type*} (s : Finset ι) (k : ℕ) (X : ι → List E → ℝ) :
    G.expectList k (fun K => ∑ i ∈ s, X i K) = ∑ i ∈ s, G.expectList k (X i) := by
  unfold TypeGraph.expectList expect
  rw [Finset.sum_comm, Finset.sum_div]

theorem expectList_mono (k : ℕ) (X Y : List E → ℝ) (h : ∀ K, K.length = k → X K ≤ Y K) :
    G.expectList k X ≤ G.expectList k Y := by
  unfold TypeGraph.expectList expect
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h _ (List.length_ofFn)) (by positivity)

theorem expectList_congr (k : ℕ) (X Y : List E → ℝ) (h : ∀ K, K.length = k → X K = Y K) :
    G.expectList k X = G.expectList k Y :=
  le_antisymm (expectList_mono G k X Y fun K hK => (h K hK).le)
    (expectList_mono G k Y X fun K hK => (h K hK).ge)

theorem expectList_nonneg (k : ℕ) (X : List E → ℝ) (h : ∀ K, K.length = k → 0 ≤ X K) :
    0 ≤ G.expectList k X := by
  have := expectList_mono G k (fun _ => 0) X h
  rwa [expectList_const] at this

theorem expectList_append (r : ℕ) : ∀ (s : ℕ) (F : List E → ℝ),
    G.expectList (r + s) F = G.expectList r (fun K1 => G.expectList s (fun K2 => F (K1 ++ K2))) := by
  induction r with
  | zero => intro s F; simp [expectList_zero]
  | succ r ih =>
    intro s F
    rw [show r + 1 + s = (r + s) + 1 by omega, expectList_succ, expectList_succ]
    congr 1
    refine Finset.sum_congr rfl fun e _ => ?_
    rw [ih]
    rfl

theorem expectList_comm (r s : ℕ) (H : List E → List E → ℝ) :
    G.expectList r (fun K1 => G.expectList s (fun K2 => H K1 K2)) =
      G.expectList s (fun K2 => G.expectList r (fun K1 => H K1 K2)) := by
  unfold TypeGraph.expectList expect
  simp only [Finset.sum_div]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => ?_
  rw [div_div, div_div, mul_comm ((Fintype.card E : ℝ) ^ s)]

/-- probability that none of the arrivals lies in `T` -/
theorem expectList_avoid (k : ℕ) (T : Finset E) :
    G.expectList k (fun K => if ∀ f ∈ T, f ∉ K then (1 : ℝ) else 0) =
      (((Fintype.card E - T.card : ℕ) : ℝ) / Fintype.card E) ^ k := by
  unfold TypeGraph.expectList expect
  have hiff : ∀ ω : Fin k → E, (∀ f ∈ T, f ∉ List.ofFn ω) ↔ ∀ i, ω i ∉ T := by
    intro ω
    simp only [List.mem_ofFn]
    constructor
    · intro h i hi; exact h _ hi ⟨i, rfl⟩
    · rintro h f hf ⟨i, rfl⟩; exact h i hf
  simp_rw [hiff]
  rw [Finset.sum_boole, div_pow]
  congr 1
  rw [← Fintype.card_subtype]
  rw [Fintype.card_congr (Equiv.subtypePiEquivPi (p := fun _ (e : E) => e ∉ T))]
  rw [Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  push_cast
  congr 1
  rw [Fintype.card_subtype, Finset.filter_not, Finset.filter_mem_eq_inter, Finset.univ_inter,
    Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ]
end ExpL
namespace Found

set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E]

/-! ### Expectations -/

theorem card_pos_of (G : TypeGraph V E) : 0 < Fintype.card E := by
  have := G.nonempty; exact Fintype.card_pos

theorem expect_succ (k : ℕ) (X : (Fin (k + 1) → E) → ℝ) :
    expect (k + 1) X = (1 / (Fintype.card E : ℝ)) * ∑ e : E, expect k (fun ω => X (Fin.cons e ω)) := by
  unfold expect
  rw [← (Fin.consEquiv fun _ => E).sum_comp, Fintype.sum_prod_type]
  rw [← Finset.sum_div, pow_succ]
  rcases Nat.eq_zero_or_pos (Fintype.card E) with h | h
  · simp [h]
  · have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast h.ne'
    field_simp
    rfl

theorem expect_const (G : TypeGraph V E) (k : ℕ) (c : ℝ) : expect (E := E) k (fun _ => c) = c := by
  unfold expect
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, nsmul_eq_mul]
  have : (Fintype.card E : ℝ) ≠ 0 := by exact_mod_cast (card_pos_of G).ne'
  push_cast
  field_simp

theorem expect_add (k : ℕ) (X Y : (Fin k → E) → ℝ) :
    expect k (fun ω => X ω + Y ω) = expect k X + expect k Y := by
  unfold expect; rw [Finset.sum_add_distrib, add_div]

theorem expect_sub (k : ℕ) (X Y : (Fin k → E) → ℝ) :
    expect k (fun ω => X ω - Y ω) = expect k X - expect k Y := by
  unfold expect; rw [Finset.sum_sub_distrib, sub_div]

theorem expect_mul_const (k : ℕ) (c : ℝ) (X : (Fin k → E) → ℝ) :
    expect k (fun ω => c * X ω) = c * expect k X := by
  unfold expect; rw [← Finset.mul_sum, mul_div_assoc]

theorem expect_mono (k : ℕ) (X Y : (Fin k → E) → ℝ) (h : ∀ ω, X ω ≤ Y ω) :
    expect k X ≤ expect k Y := by
  unfold expect
  apply div_le_div_of_nonneg_right (Finset.sum_le_sum fun ω _ => h ω) (by positivity)

theorem expect_nonneg (k : ℕ) (X : (Fin k → E) → ℝ) (h : ∀ ω, 0 ≤ X ω) : 0 ≤ expect k X := by
  unfold expect
  exact div_nonneg (Finset.sum_nonneg fun ω _ => h ω) (by positivity)

/-! ### Histories -/

/-- edges selected in a history -/
noncomputable def sel (h : List (E × Bool)) : Finset E := Finset.univ.filter fun e => (e, true) ∈ h

theorem sel_nil : sel ([] : List (E × Bool)) = ∅ := by simp [sel]

theorem sel_true (h : List (E × Bool)) (e : E) : sel (h ++ [(e, true)]) = insert e (sel h) := by
  ext x; simp [sel, or_comm]

theorem sel_false (h : List (E × Bool)) (e : E) : sel (h ++ [(e, false)]) = sel h := by
  ext x; simp [sel]

variable (G : TypeGraph V E)

theorem histMatched_eq (h : List (E × Bool)) : G.histMatched h = G.verts (sel h) := by
  ext v
  simp only [TypeGraph.histMatched, TypeGraph.verts, sel, Set.mem_ofPred_eq, Finset.mem_filter,
    Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, h2, hv⟩
    exact ⟨p.1, by rw [← h2]; exact hp, hv⟩
  · rintro ⟨e, he, hv⟩
    exact ⟨(e, true), he, rfl, hv⟩

theorem canMatch_iff (h : List (E × Bool)) (e : E) : G.CanMatch h e ↔ G.FreeFor ∅ (sel h) e := by
  simp only [TypeGraph.CanMatch, TypeGraph.FreeFor, histMatched_eq, Set.mem_empty_iff_false,
    not_false_eq_true, true_and]

theorem exists_mem_ends (e : E) : ∃ v, v ∈ G.ends e := by
  induction G.ends e using Sym2.ind with
  | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩

theorem not_mem_of_free {X : Set V} {S : Finset E} {e : E} (h : G.FreeFor X S e) : e ∉ S := by
  intro he
  obtain ⟨v, hv⟩ := exists_mem_ends G e
  exact (h v hv).2 ⟨e, he, hv⟩

theorem runFrom_cons (allowed : ℕ → E → Prop) (X : Set V) (k : ℕ) (e : E) (K : List E) (S : Finset E) :
    G.runFrom allowed X k (e :: K) S =
      G.runFrom allowed X (k + 1) K (if allowed k e ∧ G.FreeFor X S e then insert e S else S) := rfl

/-! ### Rule algorithms: value = expected size of the realized run -/

theorem algValue_rule (allowed : ℕ → E → Prop) :
    ∀ r (h : List (E × Bool)), G.algValue (ruleAlg allowed) r h =
      expect r (fun ω : Fin r → E =>
        ((G.runFrom allowed ∅ (h.length + 1) (List.ofFn ω) (sel h)).card : ℝ) - (sel h).card) := by
  intro r
  induction r with
  | zero =>
    intro h
    simp [TypeGraph.algValue, expect, TypeGraph.runFrom]
  | succ r ih =>
    intro h
    rw [expect_succ]
    simp only [TypeGraph.algValue]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun e _ => ?_
    congr 1
    simp only [List.ofFn_succ, Fin.cons_zero, Fin.cons_succ]
    have hprob : (ruleAlg allowed).prob h e = if allowed (h.length + 1) e then 1 else 0 := rfl
    simp_rw [runFrom_cons]
    by_cases hc : G.CanMatch h e
    · have hf := (canMatch_iff G h e).mp hc
      rw [if_pos hc, hprob]
      by_cases ha : allowed (h.length + 1) e
      · rw [if_pos ha, if_pos ⟨ha, hf⟩, ih, sel_true]
        simp only [List.length_append, List.length_singleton, one_mul, sub_self, zero_mul, add_zero]
        rw [Finset.card_insert_of_notMem (not_mem_of_free G hf)]
        have := expect_sub (E := E) r
          (fun ω => ((G.runFrom allowed ∅ (h.length + 1 + 1) (List.ofFn ω) (insert e (sel h))).card : ℝ))
          (fun _ => ((sel h).card : ℝ) + 1)
        have h2 := expect_sub (E := E) r
          (fun ω => ((G.runFrom allowed ∅ (h.length + 1 + 1) (List.ofFn ω) (insert e (sel h))).card : ℝ))
          (fun _ => ((sel h).card : ℝ))
        rw [expect_const G] at this h2
        push_cast
        rw [this, h2]; ring
      · rw [if_neg ha, if_neg (fun h' => ha h'.1), ih (h ++ [(e, false)]), sel_false]
        simp
    · rw [if_neg hc, if_neg (fun h' => hc ((canMatch_iff G h e).mpr h'.2)), ih (h ++ [(e, false)]),
        sel_false]
      simp

theorem expAlg_rule (allowed : ℕ → E → Prop) :
    G.expAlg (ruleAlg allowed) =
      G.expectList G.m (fun K => ((G.runFrom allowed ∅ 1 K ∅).card : ℝ)) := by
  unfold TypeGraph.expAlg TypeGraph.expectList
  rw [algValue_rule]
  simp [sel_nil]

end Found
namespace SMR
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem sm_run (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) :
    ∀ (K : List E) (k : ℕ) (S : Finset E), S ⊆ M →
      G.runFrom (fun _ e => e ∈ M) ∅ k K S = S ∪ M.filter (fun e => e ∈ K) := by
  intro K
  induction K with
  | nil => intro k S _; simp [TypeGraph.runFrom]
  | cons e K ih =>
    intro k S hS
    simp only [TypeGraph.runFrom]
    by_cases he : e ∈ M
    · by_cases heS : e ∈ S
      · have hnf : ¬ G.FreeFor ∅ S e := by
          intro hf
          obtain ⟨v, hv⟩ : ∃ v, v ∈ G.ends e := by
            induction G.ends e using Sym2.ind with
            | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
          exact (hf v hv).2 ⟨e, heS, hv⟩
        rw [if_neg (fun h => hnf h.2), ih (k + 1) S hS]
        ext x; simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons]
        constructor
        · rintro (h | ⟨h1, h2⟩)
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inr h2⟩
        · rintro (h | ⟨h1, rfl | h2⟩)
          · exact Or.inl h
          · exact Or.inl heS
          · exact Or.inr ⟨h1, h2⟩
      · have hfree : G.FreeFor ∅ S e := by
          intro v hv
          refine ⟨Set.notMem_empty v, ?_⟩
          rintro ⟨f, hf, hvf⟩
          have hfe : f ≠ e := fun h => heS (h ▸ hf)
          exact hM f (hS hf) e he hfe v hvf hv
        rw [if_pos ⟨he, hfree⟩, ih (k + 1) (insert e S) (Finset.insert_subset he hS)]
        ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_filter, List.mem_cons]
        constructor
        · rintro ((rfl | h) | ⟨h1, h2⟩)
          · exact Or.inr ⟨he, Or.inl rfl⟩
          · exact Or.inl h
          · exact Or.inr ⟨h1, Or.inr h2⟩
        · rintro (h | ⟨h1, rfl | h2⟩)
          · exact Or.inl (Or.inr h)
          · exact Or.inl (Or.inl rfl)
          · exact Or.inr ⟨h1, h2⟩
    · rw [if_neg (fun h => he h.1), ih (k + 1) S hS]
      ext x; simp only [Finset.mem_union, Finset.mem_filter, List.mem_cons]
      constructor
      · rintro (h | ⟨h1, h2⟩)
        · exact Or.inl h
        · exact Or.inr ⟨h1, Or.inr h2⟩
      · rintro (h | ⟨h1, rfl | h2⟩)
        · exact Or.inl h
        · exact absurd h1 he
        · exact Or.inr ⟨h1, h2⟩

end SMR
namespace Decomp
set_option linter.unusedSectionVars false
variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

theorem runFrom_append (allowed : ℕ → E → Prop) (X : Set V) :
    ∀ (K1 K2 : List E) (k : ℕ) (S : Finset E),
      G.runFrom allowed X k (K1 ++ K2) S = G.runFrom allowed X (k + K1.length) K2 (G.runFrom allowed X k K1 S) := by
  intro K1
  induction K1 with
  | nil => intro K2 k S; simp [TypeGraph.runFrom]
  | cons e K1 ih =>
    intro K2 k S
    simp only [List.cons_append, TypeGraph.runFrom, List.length_cons]
    rw [ih]
    congr 1; omega

theorem runFrom_congr (allowed allowed' : ℕ → E → Prop) (X : Set V) :
    ∀ (K : List E) (k : ℕ) (S : Finset E), (∀ j < K.length, ∀ e, allowed (k + j) e ↔ allowed' (k + j) e) →
      G.runFrom allowed X k K S = G.runFrom allowed' X k K S := by
  intro K
  induction K with
  | nil => intro k S _; rfl
  | cons e K ih =>
    intro k S h
    simp only [TypeGraph.runFrom]
    have h0 : allowed k e ↔ allowed' k e := by simpa using h 0 (by simp) e
    have hS : (if allowed k e ∧ G.FreeFor X S e then insert e S else S) =
        (if allowed' k e ∧ G.FreeFor X S e then insert e S else S) := by
      by_cases hf : G.FreeFor X S e
      · by_cases ha : allowed k e
        · rw [if_pos ⟨ha, hf⟩, if_pos ⟨h0.mp ha, hf⟩]
        · rw [if_neg (fun h' => ha h'.1), if_neg (fun h' => ha (h0.mpr h'.1))]
      · rw [if_neg (fun h' => hf h'.2), if_neg (fun h' => hf h'.2)]
    rw [hS]
    apply ih
    intro j hj e'
    have := h (j + 1) (by simp; omega) e'
    rwa [show k + (j + 1) = k + 1 + j by omega] at this

theorem runFrom_true_k (X : Set V) :
    ∀ (K : List E) (k k' : ℕ) (S : Finset E),
      G.runFrom (fun _ _ => True) X k K S = G.runFrom (fun _ _ => True) X k' K S := by
  intro K
  induction K with
  | nil => intro k k' S; rfl
  | cons e K ih => intro k k' S; simp only [TypeGraph.runFrom]; exact ih _ _ _

theorem verts_union (S T : Finset E) (v : V) : v ∈ G.verts (S ∪ T) ↔ v ∈ G.verts S ∨ v ∈ G.verts T := by
  simp only [TypeGraph.verts, Set.mem_ofPred_eq, Finset.mem_union]
  constructor
  · rintro ⟨f, hf | hf, hv⟩
    · exact Or.inl ⟨f, hf, hv⟩
    · exact Or.inr ⟨f, hf, hv⟩
  · rintro (⟨f, hf, hv⟩ | ⟨f, hf, hv⟩)
    · exact ⟨f, Or.inl hf, hv⟩
    · exact ⟨f, Or.inr hf, hv⟩

theorem greedy_union (S : Finset E) :
    ∀ (K : List E) (k : ℕ) (T : Finset E), Disjoint S T →
      G.runFrom (fun _ _ => True) ∅ k K (S ∪ T) = S ∪ G.runFrom (fun _ _ => True) (G.verts S) k K T ∧
      Disjoint S (G.runFrom (fun _ _ => True) (G.verts S) k K T) := by
  intro K
  induction K with
  | nil => intro k T h; exact ⟨rfl, h⟩
  | cons e K ih =>
    intro k T hST
    simp only [TypeGraph.runFrom, true_and]
    have hfree : G.FreeFor ∅ (S ∪ T) e ↔ G.FreeFor (G.verts S) T e := by
      simp only [TypeGraph.FreeFor, Set.mem_empty_iff_false, not_false_eq_true, true_and, verts_union]
      constructor
      · intro h v hv; have := h v hv; tauto
      · intro h v hv; have := h v hv; tauto
    by_cases hf : G.FreeFor (G.verts S) T e
    · rw [if_pos (hfree.mpr hf), if_pos hf]
      have heS : e ∉ S := by
        intro he
        obtain ⟨v, hv⟩ : ∃ v, v ∈ G.ends e := by
          induction G.ends e using Sym2.ind with
          | _ a b => exact ⟨a, Sym2.mem_mk_left a b⟩
        exact (hf v hv).1 ⟨e, he, hv⟩
      have hd : Disjoint S (insert e T) := Finset.disjoint_insert_right.mpr ⟨heS, hST⟩
      rw [← (ih (k + 1) (insert e T) hd).1]
      refine ⟨?_, (ih (k + 1) (insert e T) hd).2⟩
      congr 1
      ext x; simp only [Finset.mem_insert, Finset.mem_union]; tauto
    · rw [if_neg (fun h => hf (hfree.mp h)), if_neg hf]
      exact ih (k + 1) T hST

theorem expect_M1 (M : Finset E) (hM : EdmondsMatching65.Polyhedron.IsMatching G.toGraph M) (r : ℕ) :
    G.expectList r (fun K1 => ((M.filter fun e => e ∈ K1).card : ℝ)) =
      M.card * (1 - (1 - 1 / (Fintype.card E : ℝ)) ^ r) := by
  have hm : (0 : ℝ) < Fintype.card E := by exact_mod_cast ExpL.cardE_pos G
  have h1 : ∀ K1 : List E, ((M.filter fun e => e ∈ K1).card : ℝ) =
      ∑ e ∈ M, (1 - if ∀ f ∈ ({e} : Finset E), f ∉ K1 then (1 : ℝ) else 0) := by
    intro K1
    rw [Finset.card_filter]; push_cast
    refine Finset.sum_congr rfl fun e _ => ?_
    by_cases h : e ∈ K1 <;> simp [h]
  simp_rw [h1]
  rw [ExpL.expectList_sum]
  have h2 : ∀ e ∈ M, G.expectList r (fun K1 => 1 - if ∀ f ∈ ({e} : Finset E), f ∉ K1 then (1 : ℝ) else 0)
      = 1 - (1 - 1 / (Fintype.card E : ℝ)) ^ r := by
    intro e _
    rw [ExpL.expectList_sub, ExpL.expectList_const, ExpL.expectList_avoid, Finset.card_singleton]
    congr 2
    rw [Nat.cast_sub (ExpL.cardE_pos G), sub_div, div_self hm.ne']
    simp
  rw [Finset.sum_congr rfl h2, Finset.sum_const, nsmul_eq_mul]

end Decomp
end KIIDEdgeMatch

open KIIDEdgeMatch Classical in
theorem solution {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E) (M : Finset E)
    (hM : G.IsMaxMatching M) (ρ : ℝ) (hρ₀ : 0 ≤ ρ) (hρ₁ : ρ ≤ 1) :
    G.expAlg (G.bsmFixedAlg M ρ) =
      (M.card : ℝ) * (1 - (1 - 1 / (G.m : ℝ)) ^ G.phaseOneRounds ρ) +
        G.expectList G.m (fun ω => ((G.bsmM2 M ρ ω).card : ℝ)) := by
  set r := G.phaseOneRounds ρ with hr
  set m := G.m with hmdef
  have hmE : m = Fintype.card E := rfl
  have hrm : r ≤ m := by
    have h0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : (r : ℝ) ≤ ρ * m := Nat.floor_le (by positivity)
    have : (r : ℝ) ≤ m := h1.trans (by nlinarith)
    exact_mod_cast this
  unfold TypeGraph.bsmFixedAlg
  rw [Found.expAlg_rule]
  set allowed : ℕ → E → Prop := fun k e => (k : ℝ) ≤ ρ * G.m → e ∈ M with hallowed
  have hph1 : ∀ k, 1 ≤ k → k ≤ r → ∀ e, allowed k e ↔ e ∈ M := by
    intro k _ hk e
    have : (k : ℝ) ≤ ρ * G.m := by
      have h1 : (k : ℝ) ≤ r := by exact_mod_cast hk
      exact h1.trans (Nat.floor_le (by positivity))
    simp only [hallowed]; tauto
  have hph2 : ∀ k, r + 1 ≤ k → ∀ e, allowed k e ↔ True := by
    intro k hk e
    have : ρ * G.m < (k : ℝ) := by
      have h1 := Nat.lt_floor_add_one (ρ * G.m)
      have h2 : ((r + 1 : ℕ) : ℝ) ≤ k := by exact_mod_cast hk
      push_cast at h2
      rw [hr] at h2; unfold TypeGraph.phaseOneRounds at h2
      linarith
    simp only [hallowed, iff_true]
    intro h; exact absurd h (not_le.mpr this)
  have hrun : ∀ K : List E, K.length = m →
      ((G.runFrom allowed ∅ 1 K ∅).card : ℝ) =
        ((M.filter fun e => e ∈ K.take r).card : ℝ) + ((G.bsmM2 M ρ K).card : ℝ) := by
    intro K hK
    have hsplit := Decomp.runFrom_append G allowed ∅ (K.take r) (K.drop r) 1 ∅
    rw [List.take_append_drop] at hsplit
    rw [hsplit]
    have htl : (K.take r).length = r := by simp [hK, hrm]
    rw [htl]
    have h1 : G.runFrom allowed ∅ 1 (K.take r) ∅ = G.runFrom (fun _ e => e ∈ M) ∅ 1 (K.take r) ∅ := by
      apply Decomp.runFrom_congr
      intro j hj e
      exact hph1 (1 + j) (by omega) (by omega) e
    have hM1 : G.runFrom (fun _ e => e ∈ M) ∅ 1 (K.take r) ∅ = M.filter fun e => e ∈ K.take r := by
      rw [SMR.sm_run G M hM.1 (K.take r) 1 ∅ (Finset.empty_subset _)]; simp
    have h2 : ∀ S, G.runFrom allowed ∅ (1 + r) (K.drop r) S = G.runFrom (fun _ _ => True) ∅ (1 + r) (K.drop r) S := by
      intro S
      apply Decomp.runFrom_congr
      intro j _ e
      exact hph2 (1 + r + j) (by omega) e
    rw [h1, hM1, h2]
    have hU := Decomp.greedy_union G (M.filter fun e => e ∈ K.take r) (K.drop r) (1 + r) ∅
      (Finset.disjoint_empty_right _)
    rw [Finset.union_empty] at hU
    rw [hU.1, Finset.card_union_of_disjoint hU.2]
    push_cast
    congr 2
    unfold TypeGraph.bsmM2 TypeGraph.bsmM1 TypeGraph.greedySet
    rw [← hr]
    rw [SMR.sm_run G M hM.1 (K.take r) 1 ∅ (Finset.empty_subset _), Finset.empty_union]
    rw [Decomp.runFrom_true_k G _ _ (1 + r) 1]
  rw [ExpL.expectList_congr G m _ _ hrun, ExpL.expectList_add]
  congr 1
  -- phase 1
  have := ExpL.expectList_append G r (m - r) (fun K => ((M.filter fun e => e ∈ K.take r).card : ℝ))
  rw [show r + (m - r) = m by omega] at this
  rw [this]
  have h3 : ∀ K1 : List E, K1.length = r →
      G.expectList (m - r) (fun K2 => ((M.filter fun e => e ∈ (K1 ++ K2).take r).card : ℝ)) =
        ((M.filter fun e => e ∈ K1).card : ℝ) := by
    intro K1 hK1
    simp_rw [List.take_left' hK1]
    exact ExpL.expectList_const G _ _
  rw [ExpL.expectList_congr G r _ _ h3, Decomp.expect_M1 G M hM.1 r]
  rfl

