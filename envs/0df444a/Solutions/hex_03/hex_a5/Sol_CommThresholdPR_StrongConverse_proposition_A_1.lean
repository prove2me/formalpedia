-- Prove2me | solution 1 for CommThresholdPR.StrongConverse.proposition_A_1
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T17:37:48.34944+00:00
-- url     : https://prove2.me/submissions/4674703d-2633-4052-a5bc-756c22f1ea88

import Definitions.hex_37.hex_9c.Def_CommThresholdPR_StrongConverse_LibDiv
import Definitions.hex_41.hex_cf.Def_CommThresholdPR_StrongConverse_LibProto

-- ===== inlined module A1 =====

/-! # CT.A1 — milestone `proposition_A_1` (local name `ct_proposition_A_1`) -/

noncomputable section
open scoped BigOperators
namespace CommThresholdPR.StrongConverse

set_option linter.unusedSectionVars false

section A1Tree
variable {X Y A B : Type}

/-- Alice's factor of the probability of a full transcript and output. -/
def a1_fA : BinaryTree X Y A B → X → List Bool → A → ℝ
  | .leaf pa _, x, [], a => (pa x a).toReal
  | .leaf _ _, _, _ :: _, _ => 0
  | .alice _ _ _, _, [], _ => 0
  | .alice bit l r, x, v :: h, a => (bit x v).toReal * a1_fA (if v then r else l) x h a
  | .bob _ _ _, _, [], _ => 0
  | .bob _ l r, x, v :: h, a => a1_fA (if v then r else l) x h a

/-- Bob's factor of the probability of a full transcript and output. -/
def a1_fB : BinaryTree X Y A B → Y → List Bool → B → ℝ
  | .leaf _ pb, y, [], b => (pb y b).toReal
  | .leaf _ _, _, _ :: _, _ => 0
  | .alice _ _ _, _, [], _ => 0
  | .alice _ l r, y, v :: h, b => a1_fB (if v then r else l) y h b
  | .bob _ _ _, _, [], _ => 0
  | .bob bit l r, y, v :: h, b => (bit y v).toReal * a1_fB (if v then r else l) y h b

theorem a1_run_alice (bit : X → PMF Bool) (l r : BinaryTree X Y A B) (x : X) (y : Y) :
    (BinaryTree.alice bit l r).run x y =
      (bit x).bind (fun v => ((if v then r else l).run x y).map (fun z => (v :: z.1, z.2))) := by
  show (bit x).bind (fun v => (if v then r.run x y else l.run x y).map _) = _
  congr 1; funext v; cases v <;> rfl

theorem a1_run_bob (bit : Y → PMF Bool) (l r : BinaryTree X Y A B) (x : X) (y : Y) :
    (BinaryTree.bob bit l r).run x y =
      (bit y).bind (fun v => ((if v then r else l).run x y).map (fun z => (v :: z.1, z.2))) := by
  show (bit y).bind (fun v => (if v then r.run x y else l.run x y).map _) = _
  congr 1; funext v; cases v <;> rfl

theorem a1_fA_nonneg (t : BinaryTree X Y A B) (x : X) (h : List Bool) (a : A) :
    0 ≤ a1_fA t x h a := by
  induction t generalizing h with
  | leaf pa pb => cases h <;> simp [a1_fA]
  | alice bit l r ihl ihr =>
    cases h with
    | nil => simp [a1_fA]
    | cons v h =>
      simp only [a1_fA]; exact mul_nonneg ENNReal.toReal_nonneg (by cases v <;> simp [ihl, ihr])
  | bob bit l r ihl ihr =>
    cases h with
    | nil => simp [a1_fA]
    | cons v h => cases v <;> simp only [a1_fA] <;> simp [ihl, ihr]

theorem a1_fB_nonneg (t : BinaryTree X Y A B) (y : Y) (h : List Bool) (b : B) :
    0 ≤ a1_fB t y h b := by
  induction t generalizing h with
  | leaf pa pb => cases h <;> simp [a1_fB]
  | alice bit l r ihl ihr =>
    cases h with
    | nil => simp [a1_fB]
    | cons v h => cases v <;> simp only [a1_fB] <;> simp [ihl, ihr]
  | bob bit l r ihl ihr =>
    cases h with
    | nil => simp [a1_fB]
    | cons v h =>
      simp only [a1_fB]; exact mul_nonneg ENNReal.toReal_nonneg (by cases v <;> simp [ihl, ihr])

theorem a1_run_cons_apply {Z : Type} (p : PMF (List Bool × Z)) (v : Bool) (h : List Bool) (z : Z) :
    (p.map (fun w => (v :: w.1, w.2))) (h, z) =
      match h with
      | [] => 0
      | v' :: h' => if v' = v then p (h', z) else 0 := by
  cases h with
  | nil => exact proto_map_apply_of_not_mem _ _ _ (fun w h => by simp at h)
  | cons v' h' =>
    simp only
    split_ifs with hv
    · subst hv
      exact proto_map_inj_apply p (fun w => (v' :: w.1, w.2))
        (fun a b hab => by simp only [Prod.mk.injEq, List.cons.injEq, true_and] at hab;
                            exact Prod.ext hab.1 hab.2) (h', z)
    · exact proto_map_apply_of_not_mem _ _ _ (fun w h => by
        simp only [Prod.mk.injEq, List.cons.injEq] at h; exact hv h.1.1.symm)

/-- Product form of full transcript probabilities (Proposition A.1). -/
theorem a1_run_apply (t : BinaryTree X Y A B) (x : X) (y : Y) (h : List Bool) (a : A) (b : B) :
    ((t.run x y) (h, a, b)).toReal = a1_fA t x h a * a1_fB t y h b := by
  induction t generalizing h with
  | leaf pa pb =>
    have : (BinaryTree.leaf pa pb : BinaryTree X Y A B).run x y =
        ((pa x).bind fun av => (pb y).map fun bv => (av, bv)).map (fun ab => ([], ab)) := by
      simp only [BinaryTree.run, PMF.map_bind, PMF.map_comp]; rfl
    rw [this]
    cases h with
    | nil =>
      rw [proto_map_inj_apply _ (fun ab => (([] : List Bool), ab)) (fun _ _ h => (Prod.mk.inj h).2)
        (a, b)]
      simp only [a1_fA, a1_fB]
      rw [PMF.bind_apply, tsum_eq_single a]
      · rw [proto_map_inj_apply _ (fun bv => (a, bv)) (fun _ _ h => (Prod.mk.inj h).2) b,
          ENNReal.toReal_mul]
      · intro a' ha'
        rw [proto_map_apply_of_not_mem _ _ _ (fun bv h => ha' (Prod.mk.inj h).1), mul_zero]
    | cons v h =>
      rw [proto_map_apply_of_not_mem _ _ _ (fun ab h => by simp at h)]
      simp [a1_fA, a1_fB]
  | alice bit l r ihl ihr =>
    rw [a1_run_alice]
    cases h with
    | nil =>
      rw [PMF.bind_apply]
      simp [a1_fA]
    | cons v h =>
      rw [PMF.bind_apply, tsum_eq_single v]
      · rw [a1_run_cons_apply]; simp only [if_true]
        rw [ENNReal.toReal_mul]
        cases v
        · simp only [Bool.false_eq_true, if_false]; rw [ihl]; simp only [a1_fA, a1_fB]; simp; ring
        · simp only [if_true]; rw [ihr]; simp only [a1_fA, a1_fB]; simp; ring
      · intro v' hv'
        rw [a1_run_cons_apply]; simp only
        rw [if_neg (Ne.symm hv'), mul_zero]
  | bob bit l r ihl ihr =>
    rw [a1_run_bob]
    cases h with
    | nil =>
      rw [PMF.bind_apply]
      simp [a1_fA]
    | cons v h =>
      rw [PMF.bind_apply, tsum_eq_single v]
      · rw [a1_run_cons_apply]; simp only [if_true]
        rw [ENNReal.toReal_mul]
        cases v
        · simp only [Bool.false_eq_true, if_false]; rw [ihl]; simp only [a1_fA, a1_fB]; simp; ring
        · simp only [if_true]; rw [ihr]; simp only [a1_fA, a1_fB]; simp; ring
      · intro v' hv'
        rw [a1_run_cons_apply]; simp only
        rw [if_neg (Ne.symm hv'), mul_zero]

end A1Tree

section A1Gen
variable {X Y A B : Type}

theorem a1_outer_congr {α : Type} (p : PMF α) {s t : Set α}
    (h : ∀ a ∈ p.support, (a ∈ s ↔ a ∈ t)) : p.toOuterMeasure s = p.toOuterMeasure t := by
  apply PMF.toOuterMeasure_apply_eq_of_inter_support_eq
  ext a
  simp only [Set.mem_inter_iff]
  constructor
  · rintro ⟨h1, h2⟩; exact ⟨(h a h2).1 h1, h2⟩
  · rintro ⟨h1, h2⟩; exact ⟨(h a h2).2 h1, h2⟩

theorem a1_outer_empty {α : Type} (p : PMF α) {s : Set α} (h : ∀ a ∈ p.support, a ∉ s) :
    p.toOuterMeasure s = 0 := by
  rw [show (0 : ENNReal) = p.toOuterMeasure ∅ by simp]
  exact a1_outer_congr p (fun a ha => ⟨fun hs => h a ha hs, fun h' => h'.elim⟩)

theorem a1_outer_univ {α : Type} (p : PMF α) {s : Set α} (h : ∀ a ∈ p.support, a ∈ s) :
    p.toOuterMeasure s = 1 :=
  (PMF.toOuterMeasure_apply_eq_one_iff p s).2 (fun a ha => h a ha)

theorem a1_prob_eq_outer {Ω : Type} [Fintype Ω] (q : PMF Ω) (E : Ω → Prop) :
    prob q E = (q.toOuterMeasure {b | E b}).toReal := by
  classical
  rw [prob_def, PMF.toOuterMeasure_apply_fintype,
    ENNReal.toReal_sum (fun b _ => by unfold Set.indicator; split_ifs <;> simp [q.apply_ne_top])]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  by_cases hb : E b <;> simp [Set.indicator, hb]

theorem a1_prob_iff {Ω : Type} [Fintype Ω] (p : PMF Ω) {E F : Ω → Prop} (h : ∀ z, E z ↔ F z) :
    prob p E = prob p F := by
  rw [show E = F from funext fun z => propext (h z)]

theorem a1_cprob_of {Ω : Type} [Fintype Ω] (p : PMF Ω) (E C F G : Ω → Prop)
    (hF : ∀ z, (E z ∧ C z) ↔ F z) (hG : ∀ z, C z ↔ G z) (k : ℝ)
    (hFG : prob p F = k * prob p G) (hpos : prob p G ≠ 0) : cprob p E C = k := by
  unfold cprob
  rw [a1_prob_iff p hF, a1_prob_iff p hG, hFG, mul_div_assoc, div_self hpos, mul_one]

theorem a1_cprob_sum {Ω W : Type} [Fintype Ω] [Fintype W] (p : PMF Ω) (E C F G : Ω → Prop)
    (w : Ω → W) (hF : ∀ z, (E z ∧ C z) ↔ F z) (hG : ∀ z, C z ↔ G z) (k : ℝ)
    (hterm : ∀ c, prob p (fun z => F z ∧ w z = c) = k * prob p (fun z => G z ∧ w z = c))
    (hpos : prob p G ≠ 0) : cprob p E C = k := by
  refine a1_cprob_of p E C F G hF hG k ?_ hpos
  rw [prob_eq_sum p F w, prob_eq_sum p G w, Finset.mul_sum]
  exact Finset.sum_congr rfl (fun c _ => hterm c)

theorem a1_filter_pad : ∀ (n : ℕ) (l : List Bool), l.length ≤ n →
    (List.ofFn (proto_padList n l)).filterMap id = l
  | 0, l, h => by
    have : l = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp
  | n + 1, [], _ => by
    rw [List.ofFn_succ]
    have := a1_filter_pad n [] (by simp)
    change (List.ofFn fun i : Fin n => ([] : List Bool)[i.val]?).filterMap id = [] at this
    simpa [proto_padList] using this
  | n + 1, v :: l, h => by
    rw [List.ofFn_succ]
    have := a1_filter_pad n l (by simp at h; omega)
    change (List.ofFn fun i : Fin n => l[i.val]?).filterMap id = l at this
    simpa [proto_padList] using this

theorem a1_prefix_concat (b : Bool) : ∀ (h l : List Bool),
    (h <+: l ∧ l[h.length]? = some b) ↔ h ++ [b] <+: l
  | [], [] => by simp
  | [], v :: l => by simp [eq_comm]
  | c :: h, [] => by simp
  | c :: h, v :: l => by
    simp only [List.cons_append, List.cons_prefix_cons, List.length_cons,
      List.getElem?_cons_succ]
    rw [← a1_prefix_concat b h l]; tauto

/-- Alice's factor for a full transcript `l` with output in `SA`. -/
def a1_gA : BinaryTree X Y A B → X → List Bool → Set A → ENNReal
  | .leaf pa _, x, [], SA => (pa x).toOuterMeasure SA
  | .leaf _ _, _, _ :: _, _ => 0
  | .alice _ _ _, _, [], _ => 0
  | .alice bit l r, x, v :: h, SA => bit x v * a1_gA (if v then r else l) x h SA
  | .bob _ _ _, _, [], _ => 0
  | .bob _ l r, x, v :: h, SA => a1_gA (if v then r else l) x h SA

/-- Bob's factor for a full transcript `l` with output in `SB`. -/
def a1_gB : BinaryTree X Y A B → Y → List Bool → Set B → ENNReal
  | .leaf _ pb, y, [], SB => (pb y).toOuterMeasure SB
  | .leaf _ _, _, _ :: _, _ => 0
  | .alice _ _ _, _, [], _ => 0
  | .alice _ l r, y, v :: h, SB => a1_gB (if v then r else l) y h SB
  | .bob _ _ _, _, [], _ => 0
  | .bob bit l r, y, v :: h, SB => bit y v * a1_gB (if v then r else l) y h SB

theorem a1_outer_cons {Z : Type} (p : PMF (List Bool × Z)) (v : Bool) (S : Set (List Bool × Z)) :
    (p.map (fun z => (v :: z.1, z.2))).toOuterMeasure S =
      p.toOuterMeasure {z | (v :: z.1, z.2) ∈ S} :=
  PMF.toOuterMeasure_map_apply _ _ _

theorem a1_preS (SA : Set A) (SB : Set B) (v' v : Bool) (h : List Bool) :
    {z : List Bool × A × B | (v' :: z.1, z.2) ∈
        {w : List Bool × A × B | w.1 = v :: h ∧ w.2.1 ∈ SA ∧ w.2.2 ∈ SB}} =
      if v' = v then {w | w.1 = h ∧ w.2.1 ∈ SA ∧ w.2.2 ∈ SB} else ∅ := by
  ext z; split_ifs with hv <;> simp [hv]

theorem a1_T1 (t : BinaryTree X Y A B) (x : X) (y : Y) (l : List Bool) (SA : Set A) (SB : Set B) :
    (t.run x y).toOuterMeasure {w | w.1 = l ∧ w.2.1 ∈ SA ∧ w.2.2 ∈ SB} =
      a1_gA t x l SA * a1_gB t y l SB := by
  induction t generalizing l with
  | leaf pa pb =>
    cases l with
    | nil =>
      simp only [a1_gA, a1_gB]
      rw [BinaryTree.run, PMF.toOuterMeasure_bind_apply]
      have : ∀ av, (pa x) av * ((pb y).map fun bv => (([] : List Bool), av, bv)).toOuterMeasure
          {w | w.1 = [] ∧ w.2.1 ∈ SA ∧ w.2.2 ∈ SB} =
          SA.indicator (pa x) av * (pb y).toOuterMeasure SB := by
        intro av
        rw [PMF.toOuterMeasure_map_apply]
        by_cases ha : av ∈ SA
        · rw [Set.indicator_of_mem ha]; congr 2; ext bv; simp [ha]
        · rw [Set.indicator_of_notMem ha, zero_mul]
          rw [show (Set.preimage (fun bv => (([] : List Bool), av, bv))
            {w : List Bool × A × B | w.1 = [] ∧ w.2.1 ∈ SA ∧ w.2.2 ∈ SB}) = ∅ by ext; simp [ha]]
          simp
      simp_rw [this]
      rw [ENNReal.tsum_mul_right, ← PMF.toOuterMeasure_apply]
    | cons v h =>
      simp only [a1_gA, a1_gB, zero_mul]
      exact a1_outer_empty _ (fun w hw hs => by
        have := proto_run_leaf_support pa pb x y w hw; simp [this] at hs)
  | alice bit l r ihl ihr =>
    cases l with
    | nil =>
      simp only [a1_gA, a1_gB, zero_mul]
      exact a1_outer_empty _ (fun w hw hs => proto_run_ne_nil_alice bit l r x y w hw hs.1)
    | cons v h =>
      rw [a1_run_alice, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [a1_outer_cons, a1_preS]
      cases v <;> simp [ihl, ihr, a1_gA, a1_gB] <;> ring
  | bob bit l r ihl ihr =>
    cases l with
    | nil =>
      simp only [a1_gA, a1_gB, zero_mul]
      exact a1_outer_empty _ (fun w hw hs => proto_run_ne_nil_bob bit l r x y w hw hs.1)
    | cons v h =>
      rw [a1_run_bob, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [a1_outer_cons, a1_preS]
      cases v <;> simp [ihl, ihr, a1_gA, a1_gB] <;> ring

/-- Alice's factor for the prefix `h`. -/
def a1_pA : BinaryTree X Y A B → X → List Bool → ENNReal
  | .leaf _ _, _, [] => 1
  | .leaf _ _, _, _ :: _ => 0
  | .alice _ _ _, _, [] => 1
  | .alice bit l r, x, v :: h => bit x v * a1_pA (if v then r else l) x h
  | .bob _ _ _, _, [] => 1
  | .bob _ l r, x, v :: h => a1_pA (if v then r else l) x h

/-- Bob's factor for the prefix `h`. -/
def a1_pB : BinaryTree X Y A B → Y → List Bool → ENNReal
  | .leaf _ _, _, [] => 1
  | .leaf _ _, _, _ :: _ => 0
  | .alice _ _ _, _, [] => 1
  | .alice _ l r, y, v :: h => a1_pB (if v then r else l) y h
  | .bob _ _ _, _, [] => 1
  | .bob bit l r, y, v :: h => bit y v * a1_pB (if v then r else l) y h

/-- Alice's next-bit kernel at the node reached by `h`. -/
def a1_nA : BinaryTree X Y A B → X → List Bool → Bool → ENNReal
  | .leaf _ _, _, _, _ => 1
  | .alice bit _ _, x, [], b => bit x b
  | .alice _ l r, x, v :: h, b => a1_nA (if v then r else l) x h b
  | .bob _ _ _, _, [], _ => 1
  | .bob _ l r, x, v :: h, b => a1_nA (if v then r else l) x h b

/-- Bob's next-bit kernel at the node reached by `h`. -/
def a1_nB : BinaryTree X Y A B → Y → List Bool → Bool → ENNReal
  | .leaf _ _, _, _, _ => 1
  | .alice _ _ _, _, [], _ => 1
  | .alice _ l r, y, v :: h, b => a1_nB (if v then r else l) y h b
  | .bob bit _ _, y, [], b => bit y b
  | .bob _ l r, y, v :: h, b => a1_nB (if v then r else l) y h b

@[simp] theorem a1_pA_nil (t : BinaryTree X Y A B) (x : X) : a1_pA t x [] = 1 := by
  cases t <;> rfl

@[simp] theorem a1_pB_nil (t : BinaryTree X Y A B) (y : Y) : a1_pB t y [] = 1 := by
  cases t <;> rfl

theorem a1_preP (v' v : Bool) (h : List Bool) :
    {z : List Bool × A × B | (v' :: z.1, z.2) ∈ {w : List Bool × A × B | v :: h <+: w.1}} =
      if v' = v then {w | h <+: w.1} else ∅ := by
  ext z; split_ifs with hv
  · simp [hv]
  · simp only [Set.mem_setOf_eq, List.cons_prefix_cons, Set.mem_empty_iff_false, iff_false]
    exact fun h' => hv h'.1.symm

theorem a1_T2 (t : BinaryTree X Y A B) (x : X) (y : Y) (h : List Bool) :
    (t.run x y).toOuterMeasure {w | h <+: w.1} = a1_pA t x h * a1_pB t y h := by
  induction t generalizing h with
  | leaf pa pb =>
    cases h with
    | nil => simp only [a1_pA, a1_pB, mul_one]; exact a1_outer_univ _ (fun w _ => by simp)
    | cons v h =>
      simp only [a1_pA, a1_pB, zero_mul]
      exact a1_outer_empty _ (fun w hw hs => by
        have := proto_run_leaf_support pa pb x y w hw; simp [this] at hs)
  | alice bit l r ihl ihr =>
    cases h with
    | nil => simp only [a1_pA, a1_pB, mul_one]; exact a1_outer_univ _ (fun w _ => by simp)
    | cons v h =>
      rw [a1_run_alice, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [a1_outer_cons, a1_preP]
      cases v <;> simp [ihl, ihr, a1_pA, a1_pB] <;> ring
  | bob bit l r ihl ihr =>
    cases h with
    | nil => simp only [a1_pA, a1_pB, mul_one]; exact a1_outer_univ _ (fun w _ => by simp)
    | cons v h =>
      rw [a1_run_bob, PMF.toOuterMeasure_bind_apply, tsum_fintype, Fintype.sum_bool]
      simp only [a1_outer_cons, a1_preP]
      cases v <;> simp [ihl, ihr, a1_pA, a1_pB] <;> ring

theorem a1_T3A (t : BinaryTree X Y A B) (x : X) (y : Y) (h : List Bool) (b : Bool)
    (hs : t.senderAt h = some true) :
    a1_pA t x (h ++ [b]) = a1_pA t x h * a1_nA t x h b ∧ a1_pB t y (h ++ [b]) = a1_pB t y h := by
  induction t generalizing h with
  | leaf pa pb => simp [BinaryTree.senderAt] at hs
  | alice bit l r ihl ihr =>
    cases h with
    | nil => cases b <;> simp [a1_pA, a1_pB, a1_nA]
    | cons v h =>
      cases v
      · have := ihl h (by simpa [BinaryTree.senderAt] using hs)
        simp only [List.cons_append, a1_pA, a1_pB, a1_nA, Bool.false_eq_true, if_false]
        rw [this.1, this.2, mul_assoc]; exact ⟨rfl, rfl⟩
      · have := ihr h (by simpa [BinaryTree.senderAt] using hs)
        simp only [List.cons_append, a1_pA, a1_pB, a1_nA, if_true]
        rw [this.1, this.2, mul_assoc]; exact ⟨rfl, rfl⟩
  | bob bit l r ihl ihr =>
    cases h with
    | nil => simp [BinaryTree.senderAt] at hs
    | cons v h =>
      cases v
      · have := ihl h (by simpa [BinaryTree.senderAt] using hs)
        simp only [List.cons_append, a1_pA, a1_pB, a1_nA, Bool.false_eq_true, if_false]
        exact ⟨this.1, by rw [this.2]⟩
      · have := ihr h (by simpa [BinaryTree.senderAt] using hs)
        simp only [List.cons_append, a1_pA, a1_pB, a1_nA, if_true]
        exact ⟨this.1, by rw [this.2]⟩

theorem a1_T3B (t : BinaryTree X Y A B) (x : X) (y : Y) (h : List Bool) (b : Bool)
    (hs : t.senderAt h = some false) :
    a1_pA t x (h ++ [b]) = a1_pA t x h ∧ a1_pB t y (h ++ [b]) = a1_pB t y h * a1_nB t y h b := by
  induction t generalizing h with
  | leaf pa pb => simp [BinaryTree.senderAt] at hs
  | alice bit l r ihl ihr =>
    cases h with
    | nil => simp [BinaryTree.senderAt] at hs
    | cons v h =>
      cases v
      · have := ihl h (by simpa [BinaryTree.senderAt] using hs)
        simp only [List.cons_append, a1_pA, a1_pB, a1_nB, Bool.false_eq_true, if_false]
        exact ⟨by rw [this.1], this.2⟩
      · have := ihr h (by simpa [BinaryTree.senderAt] using hs)
        simp only [List.cons_append, a1_pA, a1_pB, a1_nB, if_true]
        exact ⟨by rw [this.1], this.2⟩
  | bob bit l r ihl ihr =>
    cases h with
    | nil => cases b <;> simp [a1_pA, a1_pB, a1_nB]
    | cons v h =>
      cases v
      · have := ihl h (by simpa [BinaryTree.senderAt] using hs)
        simp only [List.cons_append, a1_pA, a1_pB, a1_nB, Bool.false_eq_true, if_false]
        rw [this.1, this.2, mul_assoc]; exact ⟨rfl, rfl⟩
      · have := ihr h (by simpa [BinaryTree.senderAt] using hs)
        simp only [List.cons_append, a1_pA, a1_pB, a1_nB, if_true]
        rw [this.1, this.2, mul_assoc]; exact ⟨rfl, rfl⟩

end A1Gen

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem a1_TP (t : BinaryTree X Y A B) (x : X) (y : Y) (τ : t.Trace) (P : A → Prop)
    (Q : B → Prop) :
    (t.run x y).toOuterMeasure {w | proto_padList (t.height + 1) w.1 = τ ∧ P w.2.1 ∧ Q w.2.2} =
      if proto_padList (t.height + 1) ((List.ofFn τ).filterMap id) = τ then
        a1_gA t x ((List.ofFn τ).filterMap id) {a | P a} *
          a1_gB t y ((List.ofFn τ).filterMap id) {b | Q b}
      else 0 := by
  have hF : ∀ w ∈ (t.run x y).support,
      (List.ofFn (proto_padList (t.height + 1) w.1)).filterMap id = w.1 := fun w hw =>
    a1_filter_pad _ _ (by have := proto_length_run_le_height t x y w hw; omega)
  split_ifs with hok
  · rw [← a1_T1]
    apply a1_outer_congr
    intro w hw
    constructor
    · rintro ⟨h1, h2, h3⟩; refine ⟨?_, h2, h3⟩; rw [← h1, hF w hw]
    · rintro ⟨h1, h2, h3⟩; refine ⟨?_, h2, h3⟩; rw [h1, hok]
  · apply a1_outer_empty
    rintro w hw ⟨h1, -, -⟩
    apply hok; rw [← h1, hF w hw]

theorem a1_law_point (π : Protocol X Y A B) (μ : PMF (X × Y)) (x0 : X) (y0 : Y)
    (r : Fin π.publicSize) (E : Record X Y A B π.History → Prop) :
    prob (π.law μ) (fun z => z.x = x0 ∧ z.y = y0 ∧ z.v.1 = r ∧ E z) =
      (μ (x0, y0)).toReal * (π.publicLaw r).toReal *
        (((π.tree r).run x0 y0).toOuterMeasure
          {w | E ⟨x0, y0, w.2.1, w.2.2, ⟨r, proto_padList ((π.tree r).height + 1) w.1⟩⟩}).toReal := by
  unfold Protocol.law
  rw [prob_bind, Finset.sum_eq_single (x0, y0)]
  · rw [prob_bind, Finset.sum_eq_single r, mul_assoc]
    · congr 2
      rw [prob_map, BinaryTree.finiteRun, a1_prob_eq_outer, PMF.toOuterMeasure_map_apply]
      congr 2
      ext w
      simp only [Set.mem_preimage, Set.mem_setOf_eq, true_and]
      exact Iff.rfl
    · intro r' _ hr'
      rw [prob_eq_zero_of_forall _ _ (fun z hz => ?_), mul_zero]
      rw [PMF.mem_support_map_iff] at hz
      obtain ⟨w, _, rfl⟩ := hz
      exact fun h => hr' h.2.2.1
    · intro h; exact absurd (Finset.mem_univ r) h
  · intro xy _ hxy
    rw [prob_eq_zero_of_forall _ _ (fun z hz => ?_), mul_zero]
    rw [PMF.mem_support_bind_iff] at hz
    obtain ⟨r', _, hz⟩ := hz
    rw [PMF.mem_support_map_iff] at hz
    obtain ⟨w, _, rfl⟩ := hz
    exact fun h => hxy (Prod.ext h.1 h.2.1)
  · intro h; exact absurd (Finset.mem_univ _) h

theorem a1_hist_eq (π : Protocol X Y A B) (r : Fin π.publicSize) (a b : (π.tree r).Trace) :
    ((⟨r, a⟩ : π.History) = ⟨r, b⟩) ↔ a = b :=
  ⟨fun h => eq_of_heq (Sigma.mk.inj_iff.mp h).2, fun h => h ▸ rfl⟩

theorem a1_M (π : Protocol X Y A B) (μ : PMF (X × Y)) (x0 : X) (y0 : Y)
    (r : Fin π.publicSize) (τ : (π.tree r).Trace) (P : A → Prop) (Q : B → Prop) :
    prob (π.law μ) (fun z => z.x = x0 ∧ z.y = y0 ∧ z.v.1 = r ∧ (z.v = ⟨r, τ⟩ ∧ P z.a ∧ Q z.b)) =
      (μ (x0, y0)).toReal * (π.publicLaw r).toReal *
        (if proto_padList ((π.tree r).height + 1) ((List.ofFn τ).filterMap id) = τ then
          (a1_gA (π.tree r) x0 ((List.ofFn τ).filterMap id) {a | P a}).toReal *
          (a1_gB (π.tree r) y0 ((List.ofFn τ).filterMap id) {b | Q b}).toReal else 0) := by
  rw [a1_law_point]
  congr 1
  have key := a1_TP (π.tree r) x0 y0 τ P Q
  calc _ = (((π.tree r).run x0 y0).toOuterMeasure
        {w | proto_padList ((π.tree r).height + 1) w.1 = τ ∧ P w.2.1 ∧ Q w.2.2}).toReal := by
          refine congrArg (fun s => (((π.tree r).run x0 y0).toOuterMeasure s).toReal)
            (Set.ext fun w => ?_)
          exact and_congr_left' (a1_hist_eq π r _ _)
    _ = _ := by rw [key]; split_ifs <;> simp [ENNReal.toReal_mul]

theorem a1_M3 (π : Protocol X Y A B) (μ : PMF (X × Y)) (x0 : X) (y0 : Y)
    (r : Fin π.publicSize) (Φ : List Bool → Prop) :
    prob (π.law μ) (fun z => z.x = x0 ∧ z.y = y0 ∧ z.v.1 = r ∧ Φ (π.bits z.v)) =
      (μ (x0, y0)).toReal * (π.publicLaw r).toReal *
        (((π.tree r).run x0 y0).toOuterMeasure {w | Φ w.1}).toReal := by
  rw [a1_law_point, a1_outer_congr _ (t := {w | Φ w.1}) (fun w hw => ?_)]
  show Φ ((List.ofFn (proto_padList ((π.tree r).height + 1) w.1)).filterMap id) ↔ Φ w.1
  rw [a1_filter_pad _ _ (by have := proto_length_run_le_height _ x0 y0 w hw; omega)]

end CommThresholdPR.StrongConverse

open CommThresholdPR.StrongConverse
open scoped BigOperators

variable {X Y A B : Type} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
  [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]
theorem solution (μ : PMF (X × Y)) (π : Protocol X Y A B) :
    (∀ r : Fin π.publicSize, π.publicLaw r ≠ 0 → ∀ t : (π.tree r).Trace,
      ∃ (u : X → ℝ) (v : Y → ℝ), (∀ x, 0 ≤ u x) ∧ (∀ y, 0 ≤ v y) ∧
        ∀ x y, 0 < prob (π.law μ) (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r) →
          cprob (π.law μ) (fun z => z.v = ⟨r,t⟩)
            (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r) = u x * v y) ∧
    localOutputs (π.law μ) ∧
    (∀ (r : Fin π.publicSize) (h : List Bool) (sender : Bool),
      (π.tree r).senderAt h = some sender → ∀ x y,
      0 < prob (π.law μ) (fun z => z.x = x ∧ z.y = y ∧ π.prefixEvent r h z) →
      ∀ b : Bool, cprob (π.law μ) (π.nextEvent h b)
        (fun z => z.x = x ∧ z.y = y ∧ π.prefixEvent r h z) =
      if sender then cprob (π.law μ) (π.nextEvent h b)
        (fun z => z.x = x ∧ π.prefixEvent r h z)
      else cprob (π.law μ) (π.nextEvent h b)
        (fun z => z.y = y ∧ π.prefixEvent r h z)) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · intro r _ t
    refine ⟨fun x => if proto_padList _ ((List.ofFn t).filterMap id) = t then
        (a1_gA (π.tree r) x ((List.ofFn t).filterMap id) {a | True}).toReal else 0,
      fun y => (a1_gB (π.tree r) y ((List.ofFn t).filterMap id) {b | True}).toReal,
      fun x => by dsimp only; split_ifs <;> simp, fun y => ENNReal.toReal_nonneg, ?_⟩
    intro x y hpos
    have hG : prob (π.law μ) (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r ∧ True) =
        (μ (x, y)).toReal * (π.publicLaw r).toReal := by
      rw [a1_law_point, a1_outer_univ _ (s := {w : List Bool × A × B | True}) (fun w _ => trivial)]; simp
    have hGC := a1_prob_iff (π.law μ) (E := fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r ∧ True)
      (F := fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r) (fun z => by simp)
    refine a1_cprob_of (π.law μ) (fun z => z.v = ⟨r, t⟩) (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r)
      (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r ∧ (z.v = ⟨r, t⟩ ∧ True ∧ True))
      (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r ∧ True) (fun z => by tauto) (fun z => by tauto)
      _ ?_ ?_
    · rw [a1_M π μ x y r t (fun _ => True) (fun _ => True), hG]
      beta_reduce
      split_ifs <;> ring
    · rw [hGC]; exact hpos.ne'
  · intro x y V hpos a0 b0
    obtain ⟨r, τ⟩ := V
    have hG_iff : ∀ z : Record X Y A B π.History,
        (z.x = x ∧ z.y = y ∧ z.v = ⟨r, τ⟩) ↔
          (z.x = x ∧ z.y = y ∧ z.v.1 = r ∧ (z.v = ⟨r, τ⟩ ∧ True ∧ True)) := fun z =>
      ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, h2, by rw [h3], h3, trivial, trivial⟩,
        fun ⟨h1, h2, _, h3, _⟩ => ⟨h1, h2, h3⟩⟩
    have hD := hpos
    rw [a1_prob_iff _ hG_iff, a1_M π μ x y r τ (fun _ => True) (fun _ => True)] at hD
    have hok : proto_padList ((π.tree r).height + 1) ((List.ofFn τ).filterMap id) = τ := by
      by_contra hn; rw [if_neg hn, mul_zero] at hD; exact lt_irrefl _ hD
    rw [if_pos hok] at hD
    have hgA : (a1_gA (π.tree r) x ((List.ofFn τ).filterMap id) {a | True}).toReal ≠ 0 := by
      intro h0; rw [h0] at hD; simp at hD
    have hgB : (a1_gB (π.tree r) y ((List.ofFn τ).filterMap id) {b | True}).toReal ≠ 0 := by
      intro h0; rw [h0] at hD; simp at hD
    have hA : cprob (π.law μ) (fun z => z.a = a0) (fun z => z.x = x ∧ z.v = ⟨r, τ⟩) =
        (a1_gA (π.tree r) x ((List.ofFn τ).filterMap id) {a | a = a0}).toReal /
          (a1_gA (π.tree r) x ((List.ofFn τ).filterMap id) {a | True}).toReal := by
      refine a1_cprob_sum (π.law μ) (fun z => z.a = a0) (fun z => z.x = x ∧ z.v = ⟨r, τ⟩)
        (fun z => z.x = x ∧ (z.v = ⟨r, τ⟩ ∧ z.a = a0))
        (fun z => z.x = x ∧ z.v = ⟨r, τ⟩) Record.y (fun z => by tauto) (fun z => Iff.rfl) _
        (fun c => ?_)
        (lt_of_lt_of_le hpos (prob_mono _ (fun z hz => ⟨hz.1, hz.2.2⟩))).ne'
      rw [a1_prob_iff (π.law μ) (E := (fun z : Record X Y A B π.History => (z.x = x ∧ (z.v = ⟨r, τ⟩ ∧ z.a = a0)) ∧ z.y = c))
          (F := fun z => z.x = x ∧ z.y = c ∧ z.v.1 = r ∧
          (z.v = ⟨r, τ⟩ ∧ z.a = a0 ∧ True))
          (fun z => ⟨fun ⟨⟨h1, h3, ha⟩, h2⟩ => ⟨h1, h2, by rw [h3], h3, ha, trivial⟩,
            fun ⟨h1, h2, _, h3, ha, _⟩ => ⟨⟨h1, h3, ha⟩, h2⟩⟩),
        a1_prob_iff (π.law μ) (E := (fun z : Record X Y A B π.History => (z.x = x ∧ z.v = ⟨r, τ⟩) ∧ z.y = c))
          (F := fun z => z.x = x ∧ z.y = c ∧ z.v.1 = r ∧
          (z.v = ⟨r, τ⟩ ∧ True ∧ True))
          (fun z => ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h1, h2, by rw [h3], h3, trivial, trivial⟩,
            fun ⟨h1, h2, _, h3, _⟩ => ⟨⟨h1, h3⟩, h2⟩⟩),
        a1_M π μ x c r τ (fun a => a = a0) (fun _ => True),
        a1_M π μ x c r τ (fun _ => True) (fun _ => True), if_pos hok, if_pos hok]
      field_simp
    have hB : cprob (π.law μ) (fun z => z.b = b0) (fun z => z.y = y ∧ z.v = ⟨r, τ⟩) =
        (a1_gB (π.tree r) y ((List.ofFn τ).filterMap id) {b | b = b0}).toReal /
          (a1_gB (π.tree r) y ((List.ofFn τ).filterMap id) {b | True}).toReal := by
      refine a1_cprob_sum (π.law μ) (fun z => z.b = b0) (fun z => z.y = y ∧ z.v = ⟨r, τ⟩)
        (fun z => z.y = y ∧ (z.v = ⟨r, τ⟩ ∧ z.b = b0))
        (fun z => z.y = y ∧ z.v = ⟨r, τ⟩) Record.x (fun z => by tauto) (fun z => Iff.rfl) _
        (fun c => ?_)
        (lt_of_lt_of_le hpos (prob_mono _ (fun z hz => ⟨hz.2.1, hz.2.2⟩))).ne'
      rw [a1_prob_iff (π.law μ) (E := (fun z : Record X Y A B π.History => (z.y = y ∧ (z.v = ⟨r, τ⟩ ∧ z.b = b0)) ∧ z.x = c))
          (F := fun z => z.x = c ∧ z.y = y ∧ z.v.1 = r ∧
          (z.v = ⟨r, τ⟩ ∧ True ∧ z.b = b0))
          (fun z => ⟨fun ⟨⟨h1, h3, hb⟩, h2⟩ => ⟨h2, h1, by rw [h3], h3, trivial, hb⟩,
            fun ⟨h2, h1, _, h3, _, hb⟩ => ⟨⟨h1, h3, hb⟩, h2⟩⟩),
        a1_prob_iff (π.law μ) (E := (fun z : Record X Y A B π.History => (z.y = y ∧ z.v = ⟨r, τ⟩) ∧ z.x = c))
          (F := fun z => z.x = c ∧ z.y = y ∧ z.v.1 = r ∧
          (z.v = ⟨r, τ⟩ ∧ True ∧ True))
          (fun z => ⟨fun ⟨⟨h1, h3⟩, h2⟩ => ⟨h2, h1, by rw [h3], h3, trivial, trivial⟩,
            fun ⟨h2, h1, _, h3, _⟩ => ⟨⟨h1, h3⟩, h2⟩⟩),
        a1_M π μ c y r τ (fun _ => True) (fun b => b = b0),
        a1_M π μ c y r τ (fun _ => True) (fun _ => True), if_pos hok, if_pos hok]
      field_simp
    rw [hA, hB]
    refine a1_cprob_of (π.law μ) (fun z => z.a = a0 ∧ z.b = b0) (fun z => z.x = x ∧ z.y = y ∧ z.v = ⟨r, τ⟩)
      (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r ∧ (z.v = ⟨r, τ⟩ ∧ z.a = a0 ∧ z.b = b0))
      (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r ∧ (z.v = ⟨r, τ⟩ ∧ True ∧ True))
      (fun z => ⟨fun ⟨⟨ha, hb⟩, h1, h2, h3⟩ => ⟨h1, h2, by rw [h3], h3, ha, hb⟩,
        fun ⟨h1, h2, _, h3, ha, hb⟩ => ⟨⟨ha, hb⟩, h1, h2, h3⟩⟩) hG_iff _ ?_
      (by rw [← a1_prob_iff _ hG_iff]; exact hpos.ne')
    rw [a1_M π μ x y r τ (fun a => a = a0) (fun b => b = b0),
      a1_M π μ x y r τ (fun _ => True) (fun _ => True), if_pos hok, if_pos hok]
    field_simp
  · intro r h sender hs x y hpos b
    have hPre : ∀ c d, prob (π.law μ)
        (fun z => z.x = c ∧ z.y = d ∧ z.v.1 = r ∧ h <+: π.bits z.v) =
        (μ (c, d)).toReal * (π.publicLaw r).toReal *
          ((a1_pA (π.tree r) c h).toReal * (a1_pB (π.tree r) d h).toReal) := by
      intro c d
      rw [a1_M3 π μ c d r (fun l => h <+: l), a1_T2, ENNReal.toReal_mul]
    have hNext : ∀ c d, prob (π.law μ) (fun z => z.x = c ∧ z.y = d ∧ z.v.1 = r ∧
        (h <+: π.bits z.v ∧ (π.bits z.v)[h.length]? = some b)) =
        (μ (c, d)).toReal * (π.publicLaw r).toReal *
          ((a1_pA (π.tree r) c (h ++ [b])).toReal * (a1_pB (π.tree r) d (h ++ [b])).toReal) := by
      intro c d
      rw [a1_M3 π μ c d r (fun l => h <+: l ∧ l[h.length]? = some b),
        show {w : List Bool × A × B | h <+: w.1 ∧ w.1[h.length]? = some b} =
          {w | h ++ [b] <+: w.1} from Set.ext fun w => a1_prefix_concat b h w.1,
        a1_T2, ENNReal.toReal_mul]
    have hposG : prob (π.law μ)
        (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r ∧ h <+: π.bits z.v) ≠ 0 := hpos.ne'
    have iffF : ∀ z, (π.nextEvent h b z ∧ (z.x = x ∧ z.y = y ∧ π.prefixEvent r h z)) ↔
        (z.x = x ∧ z.y = y ∧ z.v.1 = r ∧
          (h <+: π.bits z.v ∧ (π.bits z.v)[h.length]? = some b)) := fun z => by
      unfold Protocol.nextEvent Protocol.prefixEvent; tauto
    cases sender
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have key : ∀ c, prob (π.law μ) (fun z => z.x = c ∧ z.y = y ∧ z.v.1 = r ∧
          (h <+: π.bits z.v ∧ (π.bits z.v)[h.length]? = some b)) =
          (a1_nB (π.tree r) y h b).toReal *
            prob (π.law μ) (fun z => z.x = c ∧ z.y = y ∧ z.v.1 = r ∧ h <+: π.bits z.v) := by
        intro c
        rw [hNext, hPre, (a1_T3B _ c y h b hs).1, (a1_T3B _ c y h b hs).2, ENNReal.toReal_mul]
        ring
      have hL := a1_cprob_of (π.law μ) (π.nextEvent h b)
        (fun z => z.x = x ∧ z.y = y ∧ π.prefixEvent r h z) _
        (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r ∧ h <+: π.bits z.v) iffF (fun z => Iff.rfl) _ (key x) hposG
      have hR : cprob (π.law μ) (π.nextEvent h b) (fun z => z.y = y ∧ π.prefixEvent r h z) =
          (a1_nB (π.tree r) y h b).toReal := by
        refine a1_cprob_sum (π.law μ) (π.nextEvent h b) (fun z => z.y = y ∧ π.prefixEvent r h z)
          (fun z => z.y = y ∧ z.v.1 = r ∧
            (h <+: π.bits z.v ∧ (π.bits z.v)[h.length]? = some b))
          (fun z => z.y = y ∧ z.v.1 = r ∧ h <+: π.bits z.v) Record.x
          (fun z => by unfold Protocol.nextEvent Protocol.prefixEvent; tauto)
          (fun z => Iff.rfl) _ (fun c => ?_)
          (lt_of_lt_of_le hpos (prob_mono _ (fun z hz => ⟨hz.2.1, hz.2.2⟩))).ne'
        rw [a1_prob_iff (π.law μ) (E := (fun z : Record X Y A B π.History => (z.y = y ∧ z.v.1 = r ∧
            (h <+: π.bits z.v ∧ (π.bits z.v)[h.length]? = some b)) ∧ z.x = c))
            (F := fun z => z.x = c ∧ z.y = y ∧ z.v.1 = r ∧
            (h <+: π.bits z.v ∧ (π.bits z.v)[h.length]? = some b)) (fun z => by tauto),
          a1_prob_iff (π.law μ) (E := (fun z : Record X Y A B π.History => (z.y = y ∧ z.v.1 = r ∧ h <+: π.bits z.v) ∧ z.x = c))
            (F := fun z => z.x = c ∧ z.y = y ∧ z.v.1 = r ∧ h <+: π.bits z.v)
            (fun z => by tauto)]
        exact key c
      rw [hL, hR]
    · simp only [↓reduceIte]
      have key : ∀ c, prob (π.law μ) (fun z => z.x = x ∧ z.y = c ∧ z.v.1 = r ∧
          (h <+: π.bits z.v ∧ (π.bits z.v)[h.length]? = some b)) =
          (a1_nA (π.tree r) x h b).toReal *
            prob (π.law μ) (fun z => z.x = x ∧ z.y = c ∧ z.v.1 = r ∧ h <+: π.bits z.v) := by
        intro c
        rw [hNext, hPre, (a1_T3A _ x c h b hs).1, (a1_T3A _ x c h b hs).2, ENNReal.toReal_mul]
        ring
      have hL := a1_cprob_of (π.law μ) (π.nextEvent h b)
        (fun z => z.x = x ∧ z.y = y ∧ π.prefixEvent r h z) _
        (fun z => z.x = x ∧ z.y = y ∧ z.v.1 = r ∧ h <+: π.bits z.v) iffF (fun z => Iff.rfl) _ (key y) hposG
      have hR : cprob (π.law μ) (π.nextEvent h b) (fun z => z.x = x ∧ π.prefixEvent r h z) =
          (a1_nA (π.tree r) x h b).toReal := by
        refine a1_cprob_sum (π.law μ) (π.nextEvent h b) (fun z => z.x = x ∧ π.prefixEvent r h z)
          (fun z => z.x = x ∧ z.v.1 = r ∧
            (h <+: π.bits z.v ∧ (π.bits z.v)[h.length]? = some b))
          (fun z => z.x = x ∧ z.v.1 = r ∧ h <+: π.bits z.v) Record.y
          (fun z => by unfold Protocol.nextEvent Protocol.prefixEvent; tauto)
          (fun z => Iff.rfl) _ (fun c => ?_)
          (lt_of_lt_of_le hpos (prob_mono _ (fun z hz => ⟨hz.1, hz.2.2⟩))).ne'
        rw [a1_prob_iff (π.law μ) (E := (fun z : Record X Y A B π.History => (z.x = x ∧ z.v.1 = r ∧
            (h <+: π.bits z.v ∧ (π.bits z.v)[h.length]? = some b)) ∧ z.y = c))
            (F := fun z => z.x = x ∧ z.y = c ∧ z.v.1 = r ∧
            (h <+: π.bits z.v ∧ (π.bits z.v)[h.length]? = some b)) (fun z => by tauto),
          a1_prob_iff (π.law μ) (E := (fun z : Record X Y A B π.History => (z.x = x ∧ z.v.1 = r ∧ h <+: π.bits z.v) ∧ z.y = c))
            (F := fun z => z.x = x ∧ z.y = c ∧ z.v.1 = r ∧ h <+: π.bits z.v)
            (fun z => by tauto)]
        exact key c
      rw [hL, hR]

