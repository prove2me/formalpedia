-- Prove2me | solution 1 for PvsNP.five_permutations_admit_a_nontrivial_commutator_closed_family
-- status  : ACCEPTED   (prove)
-- author  : @Jie Luo
-- created : 2026-12-05T20:21:45.850773+00:00
-- url     : https://prove2.me/submissions/a10b5a7e-ff9c-470c-b6ec-271e3252c161

import Mathlib

namespace PvsNP.PaddedGroupFormula

inductive Tree : ℕ → Type
  | leaf (answer : Bool) : Tree 0
  | and {depth : ℕ} (left right : Tree depth) : Tree (depth + 1)
  | or {depth : ℕ} (left right : Tree depth) : Tree (depth + 1)

def truth : {depth : ℕ} → Tree depth → Bool
  | _, .leaf answer => answer
  | _, .and left right => truth left && truth right
  | _, .or left right => truth left || truth right

variable {G : Type*} [Group G]

def inverseWord (word : List G) : List G := word.reverse.map Inv.inv

theorem inverseWord_product (word : List G) :
    (inverseWord word).prod = word.prod⁻¹ := by
  induction word with
  | nil => simp [inverseWord]
  | cons g tail ih =>
      change (inverseWord (g :: tail)).prod = (g * tail.prod)⁻¹
      rw [inverseWord, List.reverse_cons, List.map_append, List.prod_append]
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one]
      change (inverseWord tail).prod * g⁻¹ = (g * tail.prod)⁻¹
      rw [ih, mul_inv_rev]

def commutator (a b : G) : G := a * b * a⁻¹ * b⁻¹

def commutatorWord (left right : List G) : List G :=
  left ++ right ++ inverseWord left ++ inverseWord right

theorem commutatorWord_product (left right : List G) :
    (commutatorWord left right).prod = commutator left.prod right.prod := by
  simp [commutatorWord, commutator, List.prod_append, inverseWord_product, mul_assoc]

def block (len : ℕ) (value : G) : List G :=
  value :: List.replicate (len - 1) 1

theorem block_product (len : ℕ) (value : G) : (block len value).prod = value := by
  simp [block]

theorem block_length {len : ℕ} (positive : 0 < len) (value : G) :
    (block len value).length = len := by
  simp [block]
  omega

/-- Both truth polarities use five slots of equal length per gate. -/
def compile (split : G → G × G) : {depth : ℕ} → Tree depth → G → List G × List G
  | _, .leaf answer, goal => ([if answer then goal else 1], [if answer then 1 else goal])
  | depth + 1, .and left right, goal =>
    let word := commutatorWord (compile split left (split goal).1).1
      (compile split right (split goal).2).1
    (word ++ block (5 ^ depth) 1, inverseWord word ++ block (5 ^ depth) goal)
  | depth + 1, .or left right, goal =>
    let word := commutatorWord (compile split left (split goal).1).2
      (compile split right (split goal).2).2
    (inverseWord word ++ block (5 ^ depth) goal, word ++ block (5 ^ depth) 1)

theorem compile_length (split : G → G × G) {depth : ℕ} (tree : Tree depth) (goal : G) :
    (compile split tree goal).1.length = 5 ^ depth ∧
      (compile split tree goal).2.length = 5 ^ depth := by
  induction tree generalizing goal with
  | leaf _ => simp [compile]
  | @and depth left right ihLeft ihRight =>
      have positive : 0 < 5 ^ depth := by positivity
      simp [compile, inverseWord, commutatorWord, block_length positive, ihLeft, ihRight, pow_succ]
      omega
  | @or depth left right ihLeft ihRight =>
      have positive : 0 < 5 ^ depth := by positivity
      simp [compile, inverseWord, commutatorWord, block_length positive, ihLeft, ihRight, pow_succ]
      omega

private theorem and_gate (u v : Bool) (a b g : G) (split : commutator a b = g) :
    commutator (if u then a else 1) (if v then b else 1) = if u && v then g else 1 := by
  cases u <;> cases v <;> simp_all [commutator, mul_assoc]

private theorem opposite_gate (v : Bool) (g : G) :
    (if v then g else 1)⁻¹ * g = if v then 1 else g := by
  cases v <;> simp

private theorem swap_test (v : Bool) (g : G) :
    (if v then 1 else g) = (if !v then g else 1) := by
  cases v <;> rfl

private theorem demorgan (u v : Bool) : (!u && !v) = !(u || v) := by
  cases u <;> cases v <;> rfl

private theorem restore_polarity (v : Bool) (g : G) :
    ((if !v then 1 else g) = if v then g else 1) ∧
      (if !v then g else 1) = if v then 1 else g := by
  cases v <;> exact ⟨rfl, rfl⟩

theorem compile_product (split : G → G × G) (allowed : G → Prop)
    (split_spec : ∀ g, allowed g →
      allowed (split g).1 ∧ allowed (split g).2 ∧
        commutator (split g).1 (split g).2 = g)
    {depth : ℕ} (tree : Tree depth) (goal : G) (membership : allowed goal) :
    (compile split tree goal).1.prod = (if truth tree then goal else 1) ∧
      (compile split tree goal).2.prod = (if truth tree then 1 else goal) := by
  induction tree generalizing goal with
  | leaf answer => cases answer <;> simp [compile, truth]
  | @and depth left right ihLeft ihRight =>
      obtain ⟨allowedL, allowedR, product⟩ := split_spec goal membership
      have leftTruth := (ihLeft _ allowedL).1
      have rightTruth := (ihRight _ allowedR).1
      have core : (commutatorWord (compile split left (split goal).1).1
          (compile split right (split goal).2).1).prod =
          (if truth left && truth right then goal else 1) := by
        rw [commutatorWord_product, leftTruth, rightTruth]
        exact and_gate _ _ _ _ _ product
      simp only [compile, truth, List.prod_append, inverseWord_product, block_product, core, mul_one]
      exact ⟨rfl, opposite_gate (truth left && truth right) goal⟩
  | @or depth left right ihLeft ihRight =>
      obtain ⟨allowedL, allowedR, product⟩ := split_spec goal membership
      have leftFalse := (ihLeft _ allowedL).2
      have rightFalse := (ihRight _ allowedR).2
      have core : (commutatorWord (compile split left (split goal).1).2
          (compile split right (split goal).2).2).prod =
          (if !(truth left || truth right) then goal else 1) := by
        rw [commutatorWord_product, leftFalse, rightFalse]
        rw [swap_test (truth left), swap_test (truth right)]
        have gate := and_gate (!truth left) (!truth right) (split goal).1 (split goal).2 goal product
        simpa only [demorgan] using gate
      simp only [compile, truth, List.prod_append, inverseWord_product, block_product, core,
        mul_one, opposite_gate]
      exact restore_polarity (truth left || truth right) goal

end PvsNP.PaddedGroupFormula

namespace PvsNP.PaddedGroupFormula.Five

abbrev Perm := Equiv.Perm (Fin 5)

def first : Perm :=
  ⟨![1, 2, 3, 4, 0], ![4, 0, 1, 2, 3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def second : Perm :=
  ⟨![1, 3, 0, 4, 2], ![2, 0, 4, 1, 3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def toFirst : Perm :=
  ⟨![0, 2, 4, 3, 1], ![0, 4, 1, 3, 2],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def toSecond : Perm :=
  ⟨![0, 3, 2, 4, 1], ![0, 4, 2, 1, 3],
    by intro i; fin_cases i <;> rfl, by intro i; fin_cases i <;> rfl⟩

def target : Perm := commutator first second

theorem target_nontrivial : target ≠ 1 := by
  intro equality
  have same := congrArg (fun f : Perm => f 0) equality
  change (4 : Fin 5) = 0 at same
  exact (by decide : (4 : Fin 5) ≠ 0) same

theorem conjugate_first : toFirst * target * toFirst⁻¹ = first := by
  ext i
  fin_cases i <;> rfl

theorem conjugate_second : toSecond * target * toSecond⁻¹ = second := by
  ext i
  fin_cases i <;> rfl

/-- Every target in this conjugacy class is a commutator of two of its members. -/
theorem commutator_closed :
    ∃ allowed : Perm → Prop,
      (∃ g, allowed g ∧ g ≠ 1) ∧
      ∀ g, allowed g → ∃ a b, allowed a ∧ allowed b ∧ commutator a b = g := by
  refine ⟨fun x => ∃ u : Perm, u * target * u⁻¹ = x, ⟨target, ⟨1, by simp⟩, target_nontrivial⟩, ?_⟩
  rintro g ⟨u, rfl⟩
  refine ⟨u * first * u⁻¹, u * second * u⁻¹, ?_, ?_, ?_⟩
  · refine ⟨u * toFirst, ?_⟩
    have middle := conjugate_first
    calc
      u * toFirst * target * (u * toFirst)⁻¹ =
          u * (toFirst * target * toFirst⁻¹) * u⁻¹ := by group
      _ = u * first * u⁻¹ := by rw [middle]
  · refine ⟨u * toSecond, ?_⟩
    have middle := conjugate_second
    calc
      u * toSecond * target * (u * toSecond)⁻¹ =
          u * (toSecond * target * toSecond⁻¹) * u⁻¹ := by group
      _ = u * second * u⁻¹ := by rw [middle]
  · simp only [target, commutator]
    group

end PvsNP.PaddedGroupFormula.Five

theorem solution :
    ∃ allowed : Equiv.Perm (Fin 5) → Prop,
      (∃ g, allowed g ∧ g ≠ 1) ∧
      ∀ g, allowed g → ∃ a b, allowed a ∧ allowed b ∧ a * b * a⁻¹ * b⁻¹ = g := by
  exact PvsNP.PaddedGroupFormula.Five.commutator_closed
