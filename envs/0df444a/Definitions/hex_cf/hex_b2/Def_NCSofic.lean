-- Prove2me | Definitions.hex_cf.hex_b2.Def_NCSofic
-- name    : NCSofic
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T06:56:51.728592+00:00
-- url     : https://prove2.me/theorems/cfb29825-444e-5d7d-bd6a-3e16d5239637
-- title:
--   Translation from subgroup tests to finite permutation scores
-- statement:
--   A weighted subgroup test determines a finite table of rational payoffs. The translation computes the table and its signed words, reversing the word order to agree with composition of permutations. The score agrees on each finite action, hence the two suprema agree even when the value one is only approached in the limit.
-- source:
--   Jinzhao Wang, Noncomputability of quantum, private and classical capacities, manuscript of December 13, 2026, Theorem 1 and its Lean formalization. Lean modules include Noncomputability.SoficCodeModel, Noncomputability.SoficTestModel, Noncomputability.SoficTable, Noncomputability.SoficPrimrec.

import Definitions.hex_e2.hex_6b.Def_NCModel
import Definitions.hex_be.hex_df.Def_NCSubgroupTest
import Mathlib.Data.List.Basic

/- Noncomputability.SoficCodeModel -/
section
/-! # Finite descriptions of the conversion to permutation tests -/
namespace Noncomputability.Sofic
open SubgroupTestValue

abbrev Item := ℕ × List Word × List (List (ℕ × Bool))

def queries (T : SubgroupTestData) : List Word := T.challenges.flatMap fun c => c.2.1

def codeWord (g : ℕ) (w : Word) : Word :=
  w.reverse.flatMap fun a => if a.1 < g then [a] else []

def readLit (qs : List Word) (b : ℕ → Bool) (c : Item) (lit : ℕ × Bool) : Bool :=
  decide (lit.1 < c.2.1.length) && (b (qs.idxOf (c.2.1[lit.1]?.getD [])) == lit.2)

def passes (qs : List Word) (b : ℕ → Bool) (c : Item) : Bool :=
  c.2.2.any fun clause => clause.all (readLit qs b c)

def num (T : SubgroupTestData) (b : ℕ → Bool) : ℕ :=
  (T.challenges.map fun c => if passes (queries T) b c then c.1 else 0).sum

def testCode (T : SubgroupTestData) : ℕ × List Word × List (ℕ × ℕ × ℕ) :=
  (T.nGen, (queries T).map (codeWord T.nGen),
   (List.range (2^(queries T).length)).map fun i => (num T i.testBit, 0, T.totalWeight - 1))

def expand {k : ℕ} (b : Fin k → Bool) (i : ℕ) : Bool :=
  if h : i < k then b ⟨i,h⟩ else false

def translated (g : ℕ) (w : Word) : List (Fin g × Bool) :=
  w.reverse.flatMap fun a => if h : a.1 < g then [(⟨a.1,h⟩,a.2)] else []

end Noncomputability.Sofic
end

/- Noncomputability.SoficTestModel -/
section
/-! # The finite test with one joint table for all challenges -/

namespace Noncomputability.Sofic
open SubgroupTestValue

theorem num_le (T : SubgroupTestData) (b : ℕ → Bool) : num T b ≤ T.totalWeight := by
  unfold num SubgroupTestData.totalWeight
  generalize queries T = qs
  induction T.challenges with
  | nil => simp
  | cons c l ih =>
    simp only [List.map_cons, List.sum_cons]
    exact Nat.add_le_add (by split <;> simp) ih

def convert (T : SubgroupTestData) : PermutationTest where
  generators := T.nGen
  queries := (queries T).length
  words := fun i => translated T.nGen ((queries T).get i)
  table := fun b => (num T (expand b) : ℚ) / T.totalWeight
  table_nonneg b := by positivity
  table_le_one b := by
    by_cases h : T.totalWeight = 0
    · simp [h]
    have pos : (0 : ℚ) < T.totalWeight := by exact_mod_cast Nat.pos_of_ne_zero h
    rw [div_le_iff₀ pos, one_mul]
    exact_mod_cast num_le T (expand b)

end Noncomputability.Sofic
end

/- Noncomputability.SoficTable -/
section
/-! # Correctness of the finite permutation-test description -/

namespace Noncomputability.Sofic
open SubgroupTestValue

private theorem translated_code (g : ℕ) (w : Word) :
    (translated g w).map (fun a => (a.1.val, a.2)) = codeWord g w := by
  rw [translated, List.map_flatMap, codeWord]
  congr 1
  funext a
  by_cases h : a.1 < g <;> simp [h]

/-- Outside the query range every digit of a valid table index is zero. -/
private theorem expand_digits {k : ℕ} (i : Fin (2^k)) :
    expand (fun j : Fin k => i.val.testBit j.val) = i.val.testBit := by
  funext j
  by_cases h : j < k
  · rw [expand, dif_pos h]
  · rw [expand, dif_neg h]
    exact (Nat.testBit_lt_two_pow
      (i.isLt.trans_le (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_gt h)))).symm

/-- The denominator code stores one less than a positive denominator.
At total weight zero all numerators vanish, so both tables still agree. -/
private theorem entry_rat (T : SubgroupTestData) (b : ℕ → Bool) :
    Fraction.rat (num T b, 0, T.totalWeight - 1) = (num T b : ℚ) / T.totalWeight := by
  by_cases h : T.totalWeight = 0
  · have zero : num T b = 0 := Nat.eq_zero_of_le_zero ((num_le T b).trans_eq h)
    simp [Fraction.rat, zero]
  simp only [Fraction.rat, Nat.cast_zero, sub_zero]
  rw [← Nat.cast_one (R := ℚ), ← Nat.cast_add, Nat.sub_add_cancel (Nat.pos_of_ne_zero h)]

theorem encodes_test (T : SubgroupTestData) : EncodesTest (testCode T) (convert T) := by
  let q (i : Fin (2^(queries T).length)) : Fraction :=
    (num T i.val.testBit, 0, T.totalWeight - 1)
  refine ⟨rfl, ?_, q, ?_, ?_⟩
  · simp only [testCode, convert, translated_code]
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp
  · simp only [testCode, convert]
    apply List.ext_getElem (by simp)
    intro i hi hj
    simp [q]
  · intro i
    change Fraction.rat (num T i.val.testBit, 0, T.totalWeight - 1) =
      (num T (expand (fun j : Fin (queries T).length => i.val.testBit j.val)) : ℚ) /
        T.totalWeight
    rw [expand_digits (k := (queries T).length) i, entry_rat]

end Noncomputability.Sofic
end

/- Noncomputability.SoficPrimrec -/
section
/-! # Primitive recursion for the complete subgroup-test translation -/
namespace Noncomputability.Sofic
open SubgroupTestValue Primrec

private theorem gen_rec : Primrec SubgroupTestData.nGen :=
  fst.comp (of_equiv (e := SubgroupTestData.equivTuple))

private theorem challenges_rec : Primrec SubgroupTestData.challenges :=
  snd.comp (of_equiv (e := SubgroupTestData.equivTuple))

private theorem queries_rec : Primrec queries :=
  list_flatMap challenges_rec (fst.comp (snd.comp snd)).to₂

private theorem codeWord_rec : Primrec₂ codeWord :=
  to₂ <| list_flatMap (list_reverse.comp snd) <|
    (Primrec.ite (nat_lt.comp (fst.comp snd) (fst.comp fst))
      (list_cons.comp snd (const [])) (const [])).to₂

private theorem pow_rec : Primrec₂ (fun a b : ℕ => a ^ b) :=
  Primrec₂.unpaired'.1 Nat.Primrec.pow

private theorem bit_rec : Primrec₂ Nat.testBit := by
  refine ((Primrec.eq.comp
    (nat_mod.comp (nat_div.comp fst (pow_rec.comp (const 2) snd)) (const 2))
    (const 1)).decide).to₂.of_eq ?_
  intro i j
  exact Nat.testBit_eq_decide_div_mod_eq.symm

private theorem wordEq_rec : Primrec₂ (fun a b : Word => a == b) := by
  refine (Primrec.eq (α := Word)).decide.of_eq ?_
  intro a b
  apply Bool.eq_iff_iff.mpr
  simp

variable {α β : Type} [Primcodable α] [Primcodable β]

private theorem any_rec {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun x => (f x).any (p x) := by
  refine (list_foldr hf (const false)
    (Primrec.or.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq ?_
  intro x
  induction f x <;> simp [*]

private theorem all_rec {f : α → List β} {p : α → β → Bool}
    (hf : Primrec f) (hp : Primrec₂ p) : Primrec fun x => (f x).all (p x) := by
  refine (list_foldr hf (const true)
    (Primrec.and.comp (hp.comp fst (fst.comp snd)) (snd.comp snd)).to₂).of_eq ?_
  intro x
  induction f x <;> simp [*]

private theorem sum_rec {f : α → List ℕ} (hf : Primrec f) :
    Primrec fun x => (f x).sum :=
  list_foldr hf (const 0) (nat_add.comp (fst.comp snd) (snd.comp snd)).to₂

private theorem literal_rec {qs : α → List Word} {i : α → ℕ} {c : α → Item} {l : α → ℕ × Bool}
    (hq : Primrec qs) (hi : Primrec i) (hc : Primrec c) (hl : Primrec l) :
    Primrec fun x => readLit (qs x) (i x).testBit (c x) (l x) := by
  have hK := fst.comp (snd.comp hc)
  have hw := option_getD.comp (list_getElem?.comp hK (fst.comp hl)) (const [])
  have hj := list_findIdx hq (wordEq_rec.comp snd (hw.comp fst)).to₂
  exact Primrec.and.comp (nat_lt.comp (fst.comp hl) (list_length.comp hK)).decide
    ((dom_bool₂ (fun a b => a == b)).comp (bit_rec.comp hi hj) (snd.comp hl))

private theorem passes_rec {qs : α → List Word} {i : α → ℕ} {c : α → Item}
    (hq : Primrec qs) (hi : Primrec i) (hc : Primrec c) :
    Primrec fun x => passes (qs x) (i x).testBit (c x) :=
  any_rec (snd.comp (snd.comp hc)) <| to₂ <| all_rec snd <| to₂ <|
    literal_rec (hq.comp (fst.comp fst)) (hi.comp (fst.comp fst)) (hc.comp (fst.comp fst)) snd

private theorem num_rec : Primrec₂ fun T i => num T (Nat.testBit i) :=
  to₂ <| sum_rec (α := SubgroupTestData × ℕ) <| list_map (challenges_rec.comp fst) <| to₂ <|
    Primrec.ite (Primrec.eq.comp
      (passes_rec (queries_rec.comp (fst.comp fst)) (snd.comp fst) snd) (const true))
        (fst.comp snd) (const 0)

private theorem total_rec : Primrec SubgroupTestData.totalWeight :=
  sum_rec (list_map challenges_rec (fst.comp snd).to₂)

/-- All words and every entry of the binary-ordered acceptance table are
obtained by a primitive recursive computation on the finite description. -/
theorem primrec_testCode : Primrec testCode :=
  gen_rec.pair <| (list_map queries_rec (codeWord_rec.comp (gen_rec.comp fst) snd).to₂).pair <|
    list_map (list_range.comp (pow_rec.comp (const 2) (list_length.comp queries_rec)))
      ((num_rec.comp fst snd).pair ((const 0).pair
        (nat_sub.comp (total_rec.comp fst) (const 1)))).to₂

end Noncomputability.Sofic
end

/- Noncomputability.SoficAction -/
section
/-!
# The converted test reads the stabilizer of the same site

Permutation products act from the rightmost letter, whereas the converted
test traverses its words from the left. Reversal reconciles the two orders.
An invalid generator contributes the identity, and an invalid literal
cannot hold even when its requested bit is false.
-/

namespace Noncomputability.Sofic
open SubgroupTestValue

variable (T : SubgroupTestData) {n : ℕ} (σ : (convert T).Action n)

private theorem run_translated (w : Word) :
    (convert T).run σ (translated T.nGen w) =
      (FiniteAction.mk (nGen := T.nGen) (n+1) (Nat.succ_pos n) σ).wordPerm w := by
  let α := FiniteAction.mk (nGen := T.nGen) (n+1) (Nat.succ_pos n) σ
  let f (l : Letter) : List (convert T).Letter :=
    if h : l.1 < T.nGen then [(⟨l.1,h⟩,l.2)] else []
  have step (l : Letter) : (convert T).run σ (f l) = α.letterPerm l := by
    unfold f FiniteAction.letterPerm
    by_cases h : l.1 < T.nGen
    · rw [dif_pos h, dif_pos h]
      cases l.2 <;> rfl
    · rw [dif_neg h, dif_neg h]
      rfl
  change (convert T).run σ (w.reverse.flatMap f) = (w.map α.letterPerm).prod
  induction w with
  | nil => rfl
  | cons a w ih =>
    rw [List.reverse_cons, List.flatMap_append, List.flatMap_cons, List.flatMap_nil,
      List.append_nil, PermutationTest.Relations.run_append, step, ih,
      List.map_cons, List.prod_cons]
    rfl

variable (x : PermutationTest.Site n)

private theorem query_bit (w : Word) (hw : w ∈ queries T) :
    expand ((convert T).bits ((convert T).representatives σ) x) ((queries T).idxOf w) =
      decide ((FiniteAction.mk (nGen := T.nGen) (n+1) (Nat.succ_pos n) σ).InStab x w) := by
  have h := List.idxOf_lt_length_of_mem hw
  have hq : (queries T).idxOf w < (convert T).queries := h
  rw [expand, dif_pos hq]
  change decide ((convert T).run σ
    (translated T.nGen ((queries T).get ⟨(queries T).idxOf w,h⟩)) x = x) = _
  simp only [List.idxOf_get h, run_translated]
  rfl

private theorem readLit_iff (c : Item) (hc : c ∈ T.challenges) (lit : ℕ × Bool) :
    readLit (queries T) (expand ((convert T).bits ((convert T).representatives σ) x)) c lit =
      true ↔ (FiniteAction.mk (nGen := T.nGen) (n+1) (Nat.succ_pos n) σ).LitHolds c.2.1 x lit := by
  by_cases h : lit.1 < c.2.1.length
  · have hw : c.2.1[lit.1] ∈ queries T :=
      List.mem_flatMap.mpr ⟨c, hc, List.getElem_mem h⟩
    simp only [readLit, decide_eq_true h, Bool.true_and, beq_iff_eq,
      List.getElem?_eq_getElem h, Option.getD_some, query_bit T σ x _ hw,
      FiniteAction.LitHolds]
    exact ⟨fun eq => ⟨h,eq⟩, fun ⟨_,eq⟩ => eq⟩
  · simp [readLit, h, FiniteAction.LitHolds]

theorem passes_iff (c : Item) (hc : c ∈ T.challenges) :
    passes (queries T) (expand ((convert T).bits ((convert T).representatives σ) x)) c = true ↔
      (FiniteAction.mk (nGen := T.nGen) (n+1) (Nat.succ_pos n) σ).Passes c.2.1 c.2.2 x := by
  simp only [passes, List.any_eq_true, List.all_eq_true, readLit_iff T σ x c hc,
    FiniteAction.Passes]

end Noncomputability.Sofic
end

/- Noncomputability.SoficAverage -/
section
/-! # Averaging the scores over the same site in every challenge -/

namespace Noncomputability.Sofic
open SubgroupTestValue

variable {g : ℕ} (σ : FiniteAction g)

private theorem one_item (c : Item) :
    (∑ x : Fin σ.N, ((if σ.Passes c.2.1 c.2.2 x then c.1 else 0 : ℕ) : ℝ)) / σ.N =
      c.1 * σ.passProb c.2.1 c.2.2 := by
  simp only [Nat.cast_ite, Nat.cast_zero, ← Finset.sum_filter, Finset.sum_const,
    nsmul_eq_mul, FiniteAction.passProb, ← mul_div_assoc]
  rw [mul_comm]

theorem average_items (L : List Item) :
    (∑ x : Fin σ.N, (((L.map fun c =>
      if σ.Passes c.2.1 c.2.2 x then c.1 else 0).sum : ℕ) : ℝ)) / σ.N =
      (L.map fun c => (c.1 : ℝ) * σ.passProb c.2.1 c.2.2).sum := by
  induction L with
  | nil => simp
  | cons c cs ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Finset.sum_add_distrib,
      add_div, ih, one_item]

end Noncomputability.Sofic
end

/- Noncomputability.SoficValue -/
section
/-!
# Exact preservation of the value of a subgroup test

The weighted table agrees on every finite action. Positive cardinalities
are exactly the sizes n+1, so the two suprema agree without assuming that
an optimal finite action exists.
-/

namespace Noncomputability.Sofic
open SubgroupTestValue

theorem acceptance_eq (T : SubgroupTestData) {n : ℕ} (σ : (convert T).Action n) :
    (convert T).acceptance σ = T.value ⟨n+1, Nat.succ_pos n, σ⟩ := by
  let A : FiniteAction T.nGen := ⟨n+1, Nat.succ_pos n, σ⟩
  let v := (convert T).representatives σ
  have h (x : PermutationTest.Site n) :
      num T (expand ((convert T).bits v x)) =
      (T.challenges.map fun c => if A.Passes c.2.1 c.2.2 x then c.1 else 0).sum := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    exact if_congr (passes_iff T σ x c hc) rfl rfl
  change (∑ x : PermutationTest.Site n,
    (((num T (expand ((convert T).bits v x)) : ℚ) / T.totalWeight : ℚ) : ℝ)) /
      ((n : ℝ) + 1) = T.value A
  have sum_div (f : PermutationTest.Site n → ℝ) (r : ℝ) :
      (∑ x, f x / r) = (∑ x, f x) / r := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [Rat.cast_div, Rat.cast_natCast, h, sum_div]
  rw [div_right_comm]
  have size : (n : ℝ) + 1 = A.N := by simp [A]
  rw [size]
  exact congrArg (fun z => z / (T.totalWeight : ℝ)) (average_items A T.challenges)

theorem value_eq (T : SubgroupTestData) :
    (convert T).value = T.valSof := by
  have he (A : FiniteAction T.nGen) : T.value A ≤ (convert T).value := by
    obtain ⟨_ | n, pos, σ⟩ := A
    · exact (Nat.lt_irrefl 0 pos).elim
    rw [← acceptance_eq T (n := n) σ]
    exact ((convert T).acceptance_le_blockScore σ).trans ((convert T).blockScore_le_value n)
  have bd : BddAbove (Set.range T.value) := by
    refine ⟨(convert T).value, ?_⟩
    rintro _ ⟨A, rfl⟩
    exact he A
  haveI : Nonempty (FiniteAction T.nGen) := ⟨⟨1, Nat.one_pos, fun _ => 1⟩⟩
  refine le_antisymm (ciSup_le fun n => ?_) (ciSup_le he)
  obtain ⟨σ,h⟩ := (convert T).exists_optimal n
  rw [← h, acceptance_eq]
  exact le_ciSup bd _

end Noncomputability.Sofic
end

/- Noncomputability.SoficReduction -/
section
/-! # From a computable reduction for subgroup tests to Section III

The premise is the statement to import from the upstream formalization.
The finite translation and its computability are proved locally.
-/
namespace Noncomputability.Sofic
open SubgroupTestValue Nat.Partrec

theorem described (T : Code → SubgroupTestData) (hT : Computable T) :
    DescribedTests (fun c => convert (T c)) :=
  ⟨fun c => testCode (T c), primrec_testCode.to_comp.comp hT, fun c => encodes_test (T c)⟩

theorem hard_tests_of_sofic
    (h : ∃ T : Code → SubgroupTestData, Computable T ∧
       ∀ c, (c.eval 0).Dom ↔ (T c).valSof = 1) : HardTests := by
  obtain ⟨T,ht,hv⟩ := h
  refine ⟨fun c => convert (T c), described T ht, fun c => ?_⟩
  rw [value_eq, hv]

end Noncomputability.Sofic
end


