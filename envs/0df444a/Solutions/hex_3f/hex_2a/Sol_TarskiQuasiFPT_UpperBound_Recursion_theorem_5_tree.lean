-- Prove2me | solution 1 for TarskiQuasiFPT.UpperBound.Recursion.theorem_5_tree
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-28T14:11:57.614042+00:00
-- url     : https://prove2.me/submissions/28399555-110b-4f9b-bf5b-8cd172b6e8c5

import Mathlib
import Definitions.hex_ae.hex_fb.Def_QAlgorithms_Defs_Classical
import Definitions.hex_e3.hex_d6.Def_TarskiQuasiFPT_UpperBound_Grid
import Definitions.hex_ae.hex_3f.Def_TarskiQuasiFPT_UpperBound_QueryComplexity
import Definitions.hex_8a.hex_5e.Def_TarskiQuasiFPT_UpperBound_QueryAnswerSets
import Theorems.hex_61.hex_17.Thm_TarskiQuasiFPT_UpperBound_lemma_7
import Theorems.hex_5b.hex_81.Thm_TarskiQuasiFPT_UpperBound_lemma_10
import Theorems.hex_3d.hex_0e.Thm_TarskiQuasiFPT_UpperBound_Recursion_lemma_9_tree
import Theorems.hex_ee.hex_5e.Thm_TarskiQuasiFPT_UpperBound_Recursion_lemma_12_tree

set_option autoImplicit false

open QAlgorithms

namespace TarskiQuasiFPT.UpperBound
namespace T5Aux

/-- Run `T`, then continue with a tree chosen from the trace of (query, answer) pairs. -/
def bindTrace {ι κ α β : Type*} :
    DecisionTree ι κ α → (List (ι × κ) → DecisionTree ι κ β) → DecisionTree ι κ β
  | .leaf _, K => K []
  | .node i next, K => .node i (fun a => bindTrace (next a) (fun tr => K ((i, a) :: tr)))

theorem bindTrace_spec {ι κ α β : Type*} (T : DecisionTree ι κ α)
    (K : List (ι × κ) → DecisionTree ι κ β) (g : ι → κ) :
    (bindTrace T K).eval g = (K ((queriedPoints T g).map fun x => (x, g x))).eval g ∧
    (bindTrace T K).queries g =
      T.queries g + (K ((queriedPoints T g).map fun x => (x, g x))).queries g := by
  induction T generalizing K with
  | leaf a => simp [bindTrace, queriedPoints, DecisionTree.queries]
  | node i next ih =>
    obtain ⟨h1, h2⟩ := ih (g i) (fun tr => K ((i, g i) :: tr))
    refine ⟨?_, ?_⟩
    · simp only [bindTrace, DecisionTree.eval, queriedPoints, List.map_cons]
      exact h1
    · simp only [bindTrace, DecisionTree.queries, queriedPoints, List.map_cons]
      rw [h2]
      ring

variable {n k : ℕ}

/-- Extend a query-answer set by a trace. -/
def extTr (Q : QASet n k) : List (Point n k × (Point n k × Label)) → QASet n k
  | [] => Q
  | p :: tr => fun x => if x = p.1 then some p.2 else extTr Q tr x

theorem extTr_map (Q : QASet n k) (g : Point n k → Point n k × Label) (L : List (Point n k)) :
    extTr Q (L.map fun x => (x, g x)) = extendQA Q g L := by
  induction L with
  | nil =>
    funext x
    simp [extTr, extendQA]
  | cons y L ih =>
    funext x
    simp only [List.map_cons, extTr]
    rw [ih]
    by_cases hx : x = y
    · subst hx
      simp [extendQA]
    · simp [extendQA, hx]

theorem consistent_extend (Q : QASet n k) (g : Point n k → Point n k × Label)
    (L : List (Point n k)) (hg : Consistent g Q) : Consistent g (extendQA Q g L) := by
  intro x r hx
  unfold extendQA at hx
  split_ifs at hx with h
  · exact Option.some.inj hx
  · exact hg x r hx

theorem subset_extend (Q : QASet n k) (g : Point n k → Point n k × Label)
    (L : List (Point n k)) (hg : Consistent g Q) : QASubset Q (extendQA Q g L) := by
  intro x r hx
  unfold extendQA
  split_ifs with h
  · rw [hg x r hx]
  · exact hx

def P9 (B1 : ℕ) (Q : QASet n k) (T : DecisionTree (Point n k) (Point n k × Label) (Point n k)) :
    Prop :=
  ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
    IsSolution g (T.eval g) ∧ T.queries g ≤ B1 + 1

open Classical in
noncomputable def T9 [NeZero n] (B1 : ℕ) (Q : QASet n k) :
    DecisionTree (Point n k) (Point n k × Label) (Point n k) :=
  if h : ∃ T, P9 B1 Q T then Classical.choose h else .leaf (fun _ => 0)

theorem T9_spec [NeZero n] (B1 : ℕ) (Q : QASet n k) (h : ∃ T, P9 B1 Q T) :
    P9 B1 Q (T9 B1 Q) := by
  rw [T9, dif_pos h]
  exact Classical.choose_spec h

def P12 [NeZero n] (c : Fin k) (B2 : ℕ) (Q : QASet n k)
    (T : DecisionTree (Point n k) (Point n k × Label) Unit) : Prop :=
  ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
    T.queries g ≤ B2 + 1 ∧
    2 ^ k * (badPairs (extendQA Q g (queriedPoints T g)) c).card ≤
      (2 ^ k - 1) * (badPairs Q c).card

open Classical in
noncomputable def T12 [NeZero n] (c : Fin k) (B2 : ℕ) (Q : QASet n k) :
    DecisionTree (Point n k) (Point n k × Label) Unit :=
  if h : ∃ T, P12 c B2 Q T then Classical.choose h else .leaf ()

theorem T12_spec [NeZero n] (c : Fin k) (B2 : ℕ) (Q : QASet n k) (h : ∃ T, P12 c B2 Q T) :
    P12 c B2 Q (T12 c B2 Q) := by
  rw [T12, dif_pos h]
  exact Classical.choose_spec h

noncomputable def rounds [NeZero n] (c : Fin k) (B1 B2 : ℕ) :
    ℕ → QASet n k → DecisionTree (Point n k) (Point n k × Label) (Point n k)
  | 0, Q => T9 B1 Q
  | m + 1, Q =>
    if (badPairs Q c).card = 0 then T9 B1 Q
    else bindTrace (T12 c B2 Q) (fun tr => rounds c B1 B2 m (extTr Q tr))

theorem pot_step (N a r r' m : ℕ) (h1 : N * r' ≤ a * r) (h2 : a ^ (m + 1) * r < N ^ (m + 1)) :
    a ^ m * r' < N ^ m := by
  by_contra hc
  push Not at hc
  have : N ^ (m + 1) ≤ a ^ (m + 1) * r := by
    calc N ^ (m + 1) = N * N ^ m := by ring
      _ ≤ N * (a ^ m * r') := Nat.mul_le_mul_left _ hc
      _ = a ^ m * (N * r') := by ring
      _ ≤ a ^ m * (a * r) := Nat.mul_le_mul_left _ h1
      _ = a ^ (m + 1) * r := by ring
  omega

theorem rounds_spec [NeZero n] (c : Fin k) (B1 B2 : ℕ)
    (H9 : ∀ Q : QASet n k, IsSafeQA Q → (badPairs Q c).card = 0 → ∃ T, P9 B1 Q T)
    (H12 : ∀ Q : QASet n k, IsSafeQA Q → (badPairs Q c).card ≠ 0 → ∃ T, P12 c B2 Q T)
    (m : ℕ) : ∀ Q : QASet n k, IsSafeQA Q →
      (2 ^ k - 1) ^ m * (badPairs Q c).card < (2 ^ k) ^ m →
      ∀ g : Point n k → Point n k × Label, IsSafe g → Consistent g Q →
        IsSolution g ((rounds c B1 B2 m Q).eval g) ∧
        (rounds c B1 B2 m Q).queries g ≤ m * (B2 + 1) + (B1 + 1) := by
  induction m with
  | zero =>
    intro Q hQ hpot g hg hgQ
    have h0 : (badPairs Q c).card = 0 := by simpa using hpot
    have := T9_spec B1 Q (H9 Q hQ h0) g hg hgQ
    simp only [rounds]
    exact ⟨this.1, by omega⟩
  | succ m ih =>
    intro Q hQ hpot g hg hgQ
    by_cases h0 : (badPairs Q c).card = 0
    · have := T9_spec B1 Q (H9 Q hQ h0) g hg hgQ
      simp only [rounds, h0, if_true]
      exact ⟨this.1, by nlinarith [this.2]⟩
    · have hP := T12_spec c B2 Q (H12 Q hQ h0) g hg hgQ
      obtain ⟨he, hq⟩ := bindTrace_spec (T12 c B2 Q)
        (fun tr => rounds c B1 B2 m (extTr Q tr)) g
      rw [extTr_map] at he hq
      have hgQ' := consistent_extend Q g (queriedPoints (T12 c B2 Q) g) hgQ
      have hQ' : IsSafeQA (extendQA Q g (queriedPoints (T12 c B2 Q) g)) := ⟨g, hg, hgQ'⟩
      have hpot' := pot_step _ _ _ _ m hP.2 hpot
      obtain ⟨h1, h2⟩ := ih _ hQ' hpot' g hg hgQ'
      simp only [rounds, h0, if_false]
      rw [he, hq]
      exact ⟨h1, by nlinarith [hP.1]⟩

theorem exists_safe [NeZero n] : ∃ h : Point n k → Point n k × Label, IsSafe h := by
  refine ⟨fun _ => (fun _ => 0, Label.neg), ?_, ?_⟩
  · intro x y _
    exact le_rfl
  · intro s
    refine ⟨fun i => (s i).getD 0, ⟨?_, ?_⟩, ?_⟩
    · intro i a ha
      simp [ha]
    · intro i hi
      simp [hi]
    · rintro y ⟨hy1, hy2⟩
      funext i
      cases hs : s i with
      | none =>
        have := hy2 i hs
        simp only at this
        simp [← this]
      | some a =>
        simp [hy1 i a hs]

theorem bern (a : ℕ) : ∀ j : ℕ, a ^ j * (a + j) ≤ (a + 1) ^ j * a := by
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    calc a ^ (j + 1) * (a + (j + 1)) = a ^ j * (a * (a + j + 1)) := by ring
      _ ≤ a ^ j * ((a + 1) * (a + j)) := by
          apply Nat.mul_le_mul_left; nlinarith
      _ = (a + 1) * (a ^ j * (a + j)) := by ring
      _ ≤ (a + 1) * ((a + 1) ^ j * a) := Nat.mul_le_mul_left _ ih
      _ = (a + 1) ^ (j + 1) * a := by ring

theorem two_mul_pow_le (a : ℕ) : a ^ (a + 1) * 2 ≤ (a + 1) ^ (a + 1) := by
  rcases Nat.eq_zero_or_pos a with h | h
  · subst h; simp
  · have hb := bern a a
    have h2 : a ^ a * 2 ≤ (a + 1) ^ a := by
      have : a * (a ^ a * 2) ≤ a * (a + 1) ^ a := by
        calc a * (a ^ a * 2) = a ^ a * (a + a) := by ring
          _ ≤ (a + 1) ^ a * a := hb
          _ = a * (a + 1) ^ a := by ring
      exact Nat.le_of_mul_le_mul_left this h
    calc a ^ (a + 1) * 2 = a * (a ^ a * 2) := by ring
      _ ≤ (a + 1) * (a + 1) ^ a := Nat.mul_le_mul (by omega) h2
      _ = (a + 1) ^ (a + 1) := by ring

theorem final_arith (n k : ℕ) (hk : 1 ≤ k) (r : ℕ) (hr : r ≤ (n ^ k) ^ 2) :
    (2 ^ k - 1) ^ (2 ^ k * (2 * k * (Nat.log 2 n + 1))) * r <
      (2 ^ k) ^ (2 ^ k * (2 * k * (Nat.log 2 n + 1))) := by
  have hnL : n < 2 ^ (Nat.log 2 n + 1) := Nat.lt_pow_succ_log_self (by norm_num) n
  set L := Nat.log 2 n + 1
  set E := 2 * k * L
  have hrE : r < 2 ^ E := by
    have : (n ^ k) ^ 2 < ((2 ^ L) ^ k) ^ 2 :=
      Nat.pow_lt_pow_left (Nat.pow_lt_pow_left hnL (by omega)) (by norm_num)
    have he : ((2 ^ L) ^ k) ^ 2 = 2 ^ E := by
      rw [← pow_mul, ← pow_mul]; congr 1; simp only [E]; ring
    omega
  have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  set a := 2 ^ k - 1
  have ha : 2 ^ k = a + 1 := by omega
  rw [ha]
  have key : a ^ ((a + 1) * E) * 2 ^ E ≤ (a + 1) ^ ((a + 1) * E) := by
    have e1 : a ^ ((a + 1) * E) * 2 ^ E = (a ^ (a + 1) * 2) ^ E := by rw [mul_pow, pow_mul]
    have e2 : (a + 1) ^ ((a + 1) * E) = ((a + 1) ^ (a + 1)) ^ E := pow_mul _ _ _
    rw [e1, e2]
    exact Nat.pow_le_pow_left (two_mul_pow_le a) E
  have hpos : 0 < a ^ ((a + 1) * E) := by
    rcases Nat.eq_zero_or_pos a with h | h
    · exfalso
      have : 2 ≤ 2 ^ k := by
        calc 2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
      omega
    · exact pow_pos h _
  calc a ^ ((a + 1) * E) * r < a ^ ((a + 1) * E) * 2 ^ E := Nat.mul_lt_mul_of_pos_left hrE hpos
    _ ≤ (a + 1) ^ ((a + 1) * E) := key

end T5Aux
end TarskiQuasiFPT.UpperBound

open TarskiQuasiFPT.UpperBound TarskiQuasiFPT.UpperBound.T5Aux in
theorem solution {n k : ℕ} (hn : 1 ≤ n) (hk : 2 ≤ k) (B1 B2 : ℕ)
    (h1 : ∃ U : DecisionTree (Point n (k - 1)) (Point n (k - 1) × Label) (Point n (k - 1)),
      ∀ g : Point n (k - 1) → Point n (k - 1) × Label, IsSafe g →
        IsSolution g (U.eval g) ∧ U.queries g ≤ B1)
    (h2 : 1 ≤ k / 2 - 1 →
      ∃ U : DecisionTree (Point n (k / 2 - 1)) (Point n (k / 2 - 1) × Label) (Point n (k / 2 - 1)),
        ∀ g : Point n (k / 2 - 1) → Point n (k / 2 - 1) × Label, IsSafe g →
          IsSolution g (U.eval g) ∧ U.queries g ≤ B2) :
    ∃ T : DecisionTree (Point n k) (Point n k × Label) (Point n k),
      ∀ g : Point n k → Point n k × Label, IsSafe g →
        IsSolution g (T.eval g) ∧
        T.queries g ≤ B1 + 1 + 2 ^ k * (2 * k * (Nat.log 2 n + 1)) * (B2 + 1) := by
  have : NeZero n := ⟨by omega⟩
  let c : Fin k := ⟨k - 1, by omega⟩
  have hc : (c : ℕ) + 1 = k := by simp only [c]; omega
  have H9 : ∀ Q : QASet n k, IsSafeQA Q → (badPairs Q c).card = 0 → ∃ T, P9 B1 Q T := by
    intro Q hQ h0
    have hsep : CoordSeparable c (FixMinus Q) (FixPlus Q) := by
      intro x hx y hy
      by_contra hlt
      push Not at hlt
      have hmem : (x, y) ∈ badPairs Q c := by
        simp only [badPairs, Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨hx, hy⟩, hlt⟩
      rw [Finset.card_eq_zero] at h0
      rw [h0] at hmem
      simp at hmem
    exact Recursion.lemma_9_tree c hc Q hQ hsep B1 h1
  have H12 : ∀ Q : QASet n k, IsSafeQA Q → (badPairs Q c).card ≠ 0 → ∃ T, P12 c B2 Q T := by
    intro Q hQ h0
    have hR : (badPairs Q c).Nonempty := Finset.card_ne_zero.mp h0
    obtain ⟨Sm, Sp, hSm, hSp, hcm, hcp, hanti⟩ := lemma_10 c hc Q hQ hR
    have hSm_ne : Sm.Nonempty := by
      rcases Finset.eq_empty_or_nonempty Sm with h | h
      · exfalso
        have : ((badPairs Q c).filter fun p => p.1 ∈ Sm).card = 0 := by simp [h]
        rw [this] at hcm
        omega
      · exact h
    have hSp_ne : Sp.Nonempty := by
      rcases Finset.eq_empty_or_nonempty Sp with h | h
      · exfalso
        have : ((badPairs Q c).filter fun p => p.2 ∈ Sp).card = 0 := by simp [h]
        rw [this] at hcp
        omega
      · exact h
    obtain ⟨T, hT⟩ := Recursion.lemma_12_tree hk c hc Q hQ Sm Sp hSm hSp hSm_ne hSp_ne hanti B2 h2
    refine ⟨T, fun g hg hgQ => ⟨(hT g hg hgQ).1, ?_⟩⟩
    have hdisj := (hT g hg hgQ).2
    have hQ' : IsSafeQA (extendQA Q g (queriedPoints T g)) :=
      ⟨g, hg, consistent_extend Q g _ hgQ⟩
    obtain ⟨-, hm, hp⟩ := lemma_7 Q _ hQ hQ' (subset_extend Q g _ hgQ)
    have hN : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    rcases hdisj with hd | hd
    · set S := (badPairs Q c).filter fun p => p.1 ∈ Sm with hS
      have hdj : Disjoint (badPairs (extendQA Q g (queriedPoints T g)) c) S := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [hS, Finset.mem_filter] at hp2
        simp only [badPairs, Finset.mem_filter, Finset.mem_product] at hp1
        have : p.1 ∈ Sm ∩ FixMinus (extendQA Q g (queriedPoints T g)) :=
          Finset.mem_inter.mpr ⟨hp2.2, hp1.1.1⟩
        rw [hd] at this
        simp at this
      have hsub : badPairs (extendQA Q g (queriedPoints T g)) c ∪ S ⊆ badPairs Q c := by
        apply Finset.union_subset
        · intro p hp1
          simp only [badPairs, Finset.mem_filter, Finset.mem_product] at hp1 ⊢
          exact ⟨⟨hm hp1.1.1, hp hp1.1.2⟩, hp1.2⟩
        · rw [hS]; exact Finset.filter_subset _ _
      have hc1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdj] at hc1
      have : 2 ^ k * (badPairs (extendQA Q g (queriedPoints T g)) c).card + 2 ^ k * S.card ≤
          2 ^ k * (badPairs Q c).card := by nlinarith
      rw [Nat.sub_mul, one_mul]
      omega
    · set S := (badPairs Q c).filter fun p => p.2 ∈ Sp with hS
      have hdj : Disjoint (badPairs (extendQA Q g (queriedPoints T g)) c) S := by
        rw [Finset.disjoint_left]
        intro p hp1 hp2
        rw [hS, Finset.mem_filter] at hp2
        simp only [badPairs, Finset.mem_filter, Finset.mem_product] at hp1
        have : p.2 ∈ Sp ∩ FixPlus (extendQA Q g (queriedPoints T g)) :=
          Finset.mem_inter.mpr ⟨hp2.2, hp1.1.2⟩
        rw [hd] at this
        simp at this
      have hsub : badPairs (extendQA Q g (queriedPoints T g)) c ∪ S ⊆ badPairs Q c := by
        apply Finset.union_subset
        · intro p hp1
          simp only [badPairs, Finset.mem_filter, Finset.mem_product] at hp1 ⊢
          exact ⟨⟨hm hp1.1.1, hp hp1.1.2⟩, hp1.2⟩
        · rw [hS]; exact Finset.filter_subset _ _
      have hc1 := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdj] at hc1
      have : 2 ^ k * (badPairs (extendQA Q g (queriedPoints T g)) c).card + 2 ^ k * S.card ≤
          2 ^ k * (badPairs Q c).card := by nlinarith
      rw [Nat.sub_mul, one_mul]
      omega
  obtain ⟨h0, hh0⟩ := exists_safe (n := n) (k := k)
  let Q0 : QASet n k := fun _ => none
  have hQ0 : IsSafeQA Q0 := ⟨h0, hh0, fun x r hx => by simp [Q0] at hx⟩
  refine ⟨rounds c B1 B2 (2 ^ k * (2 * k * (Nat.log 2 n + 1))) Q0, fun g hg => ?_⟩
  have hcard : (badPairs Q0 c).card ≤ (n ^ k) ^ 2 := by
    have := Finset.card_le_univ (badPairs Q0 c)
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin] at this
    nlinarith
  have hpot := final_arith n k (by omega) _ hcard
  obtain ⟨hs, hq⟩ := rounds_spec c B1 B2 H9 H12 _ Q0 hQ0 hpot g hg
    (fun x r hx => by simp [Q0] at hx)
  exact ⟨hs, by linarith⟩
