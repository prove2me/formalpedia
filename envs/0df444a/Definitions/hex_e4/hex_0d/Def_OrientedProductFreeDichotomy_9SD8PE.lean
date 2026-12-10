-- Prove2me | Definitions.hex_e4.hex_0d.Def_OrientedProductFreeDichotomy_9SD8PE
-- name    : OrientedProductFreeDichotomy_9SD8PE
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-10T04:42:52.040961+00:00
-- url     : https://prove2.me/theorems/e40de5ab-59ca-5745-ac43-98388a2199a4
-- title:
--   Core Lean 4 Definitions for Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Col
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Separation, and Asymptotic Density Dichotomies** (`ARR-2026-107NRVNAE89SD8PE`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/OrientedProductFreeDichotomy.lean` ([AIRR.SCIENCE record `ARR-2026-107NRVNAE89SD8PE`](https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Oriented and Symmetric Product-Free Sets in Finite Groups: Universal Third-Order Coset Rigidity, Burnside Exponent-3 Collapse, Generalized Dihedral/Dicyclic Sep", AIRR.SCIENCE record ARR-2026-107NRVNAE89SD8PE, https://airr.science/papers/ARR-2026-107NRVNAE89SD8PE/ — lean/OrientedProductFreeDichotomy.lean (definitions)

/-
  Standalone zero-import, zero-sorry, zero-Classical.choice Lean 4.36.0 kernel for
  OV-78 (ARR-2026-107NRVNAE89SD8PE, v2):
  Oriented and Symmetric Product-Free Sets in Finite Groups: Exact Third-Order
  Rigidity, Burnside Collapse, Generalized Dihedral/Dicyclic Separation, and
  Benchmark Density Families.

  All 8 original v1 abstract-group theorems are preserved verbatim, and extended with
  a complete zero-Classical.choice finite-cardinality engine over `Fin n` (`cardFin`) plus
  end-to-end finite-group proofs closing every cardinality step without external
  surjectivity hypotheses (22 public theorems total: 12 strictly zero-axiom, 10 using
  only `[propext]`, 0 `Classical.choice`, 0 `Quot.sound`, 0 `sorry`):

  Part I — Abstract group theorems (8 theorems, v1 preserved + 1 new):
    1. pf_disjoint_translate
    2. half_order_rigidity_subgroup
    3. inv_pf_three_sets_disjoint
    4. third_order_rigidity_normal_subgroup
    5. pullback_preserves_pf_sym_inv
    6. sym_pf_zero_iff_exp_three
    7. inv_pf_zero_iff_exp_le_two
    8. dih_inv_pf_contained_in_base
    9. dic_inv_pf_four_sets_disjoint

  Part II — Finite-cardinality library over `Fin n` (6 theorems):
   10. cardFin_bijection
   11. cardFin_disjoint_add
   12. cardFin_three_disjoint_le
   13. cardFin_four_disjoint_le
   14. cardFin_two_compl_eq_of_sum_eq
   15. cardFin_compl_eq_of_sum_eq

  Part III — End-to-end finite-group theorems on `GroupOps (Fin n)` (7 theorems):
   16. mu_le_div_two
   17. half_order_rigidity_end_to_end
   18. mu_inv_le_div_three
   19. third_order_rigidity_end_to_end
   20. involution_pair_bound
   21. dih_inv_pf_card_le_div_six
   22. dic_inv_pf_card_le_half
-/

namespace OrientedProductFreeDichotomy

/-- Abstract group interface (0 imports, 0 axioms). -/
structure GroupOps (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul : ∀ a : G, mul one a = a
  mul_one : ∀ a : G, mul a one = a
  mul_inv : ∀ a : G, mul a (inv a) = one
  inv_mul : ∀ a : G, mul (inv a) a = one

/-- Abstract abelian group interface extending GroupOps. -/
structure AbGroupOps (H : Type) extends GroupOps H where
  mul_comm : ∀ a b : H, mul a b = mul b a

/-- Basic derived group identities (private helpers, 0 axioms). -/
theorem mul_left_cancel {G : Type} (Gops : GroupOps G) {a b c : G}
    (h : Gops.mul a b = Gops.mul a c) : b = c := by
  have h1 := congrArg (Gops.mul (Gops.inv a)) h
  rw [← Gops.mul_assoc, ← Gops.mul_assoc, Gops.inv_mul, Gops.one_mul, Gops.one_mul] at h1
  exact h1

theorem inv_eq_of_mul_eq_one {G : Type} (Gops : GroupOps G) {a b : G}
    (h : Gops.mul a b = Gops.one) : Gops.inv a = b := by
  apply mul_left_cancel Gops (a := a)
  rw [Gops.mul_inv, h]

theorem inv_inv {G : Type} (Gops : GroupOps G) (a : G) :
    Gops.inv (Gops.inv a) = a :=
  inv_eq_of_mul_eq_one Gops (Gops.inv_mul a)

theorem inv_one {G : Type} (Gops : GroupOps G) :
    Gops.inv Gops.one = Gops.one :=
  inv_eq_of_mul_eq_one Gops (Gops.one_mul Gops.one)

theorem inv_mul_rev {G : Type} (Gops : GroupOps G) (a b : G) :
    Gops.inv (Gops.mul a b) = Gops.mul (Gops.inv b) (Gops.inv a) := by
  apply inv_eq_of_mul_eq_one Gops
  calc Gops.mul (Gops.mul a b) (Gops.mul (Gops.inv b) (Gops.inv a))
      = Gops.mul a (Gops.mul (Gops.mul b (Gops.inv b)) (Gops.inv a)) := by
          rw [Gops.mul_assoc, ← Gops.mul_assoc b (Gops.inv b) (Gops.inv a)]
    _ = Gops.mul a (Gops.mul Gops.one (Gops.inv a)) := by rw [Gops.mul_inv]
    _ = Gops.mul a (Gops.inv a) := by rw [Gops.one_mul]
    _ = Gops.one := Gops.mul_inv a

/-- Core product-free predicates over an arbitrary abstract group `GroupOps G`. -/
def IsProductFree {G : Type} (Gops : GroupOps G) (S : G → Prop) : Prop :=
  ∀ a b : G, S a → S b → ¬ S (Gops.mul a b)

def IsSymmetric {G : Type} (Gops : GroupOps G) (S : G → Prop) : Prop :=
  ∀ a : G, S a → S (Gops.inv a)

def IsOriented {G : Type} (Gops : GroupOps G) (S : G → Prop) : Prop :=
  ∀ a : G, S a → ¬ S (Gops.inv a)

def IsSymPF {G : Type} (Gops : GroupOps G) (S : G → Prop) : Prop :=
  IsProductFree Gops S ∧ IsSymmetric Gops S

def IsInvPF {G : Type} (Gops : GroupOps G) (S : G → Prop) : Prop :=
  IsProductFree Gops S ∧ IsOriented Gops S

/- ============================================================================
   PART I: ABSTRACT-GROUP STRUCTURAL THEOREMS
   ============================================================================ -/

/-- Generalized dihedral group Dih(H) = H x Bool with (h1, false) = h1, (h2, true) = s*h2. -/
def dihOps {H : Type} (Hops : AbGroupOps H) : GroupOps (H × Bool) where
  one := (Hops.one, false)
  mul := fun ⟨a, ba⟩ ⟨b, bb⟩ =>
    if ba then (Hops.mul a (Hops.inv b), !bb)
    else (Hops.mul a b, bb)
  inv := fun ⟨a, b⟩ =>
    if b then (a, true) else (Hops.inv a, false)
  mul_assoc := by
    intro ⟨a, ba⟩ ⟨b, bb⟩ ⟨c, bc⟩
    cases ba <;> cases bb <;> cases bc <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Bool.not_true, Prod.mk.injEq, and_true]
    · exact Hops.mul_assoc a b c
    · exact Hops.mul_assoc a b c
    · exact Hops.mul_assoc a b (Hops.inv c)
    · exact Hops.mul_assoc a b (Hops.inv c)
    · rw [inv_mul_rev Hops.toGroupOps, Hops.mul_comm (Hops.inv c), Hops.mul_assoc]
    · rw [inv_mul_rev Hops.toGroupOps, Hops.mul_comm (Hops.inv c), Hops.mul_assoc]
    · rw [inv_mul_rev Hops.toGroupOps, inv_inv Hops.toGroupOps, Hops.mul_comm c, Hops.mul_assoc]
    · rw [inv_mul_rev Hops.toGroupOps, inv_inv Hops.toGroupOps, Hops.mul_comm c, Hops.mul_assoc]
  one_mul := by
    intro ⟨a, b⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Hops.one_mul]
  mul_one := by
    intro ⟨a, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Hops.mul_one]
    · simp only [↓reduceIte, Bool.not_false, inv_one Hops.toGroupOps, Hops.mul_one]
  mul_inv := by
    intro ⟨a, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Hops.mul_inv]
    · simp only [↓reduceIte, Bool.not_true, Hops.mul_inv]
  inv_mul := by
    intro ⟨a, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Hops.inv_mul]
    · simp only [↓reduceIte, Bool.not_true, Hops.mul_inv]

/-- Generalized dicyclic group Dic(A, z) = A x Bool with z in A satisfying z^2 = 1:
    (a, false) = a, (a, true) = a*x, where x^2 = z and x*a = a^{-1}*x. -/
def dicOps {A : Type} (Aops : AbGroupOps A) (z : A) (hz2 : Aops.mul z z = Aops.one) :
    GroupOps (A × Bool) where
  one := (Aops.one, false)
  mul := fun ⟨a, ba⟩ ⟨b, bb⟩ =>
    if ba then
      if bb then (Aops.mul (Aops.mul a (Aops.inv b)) z, false)
      else (Aops.mul a (Aops.inv b), true)
    else
      (Aops.mul a b, bb)
  inv := fun ⟨a, b⟩ =>
    if b then (Aops.mul z a, true) else (Aops.inv a, false)
  mul_assoc := by
    intro ⟨a, ba⟩ ⟨b, bb⟩ ⟨c, bc⟩
    have hz_inv : Aops.inv z = z := inv_eq_of_mul_eq_one Aops.toGroupOps hz2
    cases ba <;> cases bb <;> cases bc <;>
    simp only [Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq, and_true]
    · exact Aops.mul_assoc a b c
    · exact Aops.mul_assoc a b c
    · exact Aops.mul_assoc a b (Aops.inv c)
    · rw [Aops.mul_assoc, Aops.mul_assoc, Aops.mul_assoc]
    · rw [inv_mul_rev Aops.toGroupOps, Aops.mul_comm (Aops.inv c), Aops.mul_assoc]
    · rw [inv_mul_rev Aops.toGroupOps, Aops.mul_comm (Aops.inv c), Aops.mul_assoc, Aops.mul_assoc, Aops.mul_assoc, Aops.mul_assoc]
    · rw [inv_mul_rev Aops.toGroupOps, inv_inv Aops.toGroupOps, Aops.mul_comm c,
          Aops.mul_assoc, Aops.mul_assoc, Aops.mul_comm z c, Aops.mul_assoc, Aops.mul_assoc]
    · rw [inv_mul_rev Aops.toGroupOps, inv_mul_rev Aops.toGroupOps, inv_inv Aops.toGroupOps, hz_inv]
      calc Aops.mul (Aops.mul (Aops.mul a (Aops.inv b)) z) c
          = Aops.mul a (Aops.mul (Aops.inv b) (Aops.mul z c)) := by
              rw [Aops.mul_assoc, Aops.mul_assoc]
        _ = Aops.mul a (Aops.mul z (Aops.mul c (Aops.inv b))) := by
              rw [Aops.mul_comm z c, ← Aops.mul_assoc (Aops.inv b) c z,
                  Aops.mul_comm (Aops.inv b) c, Aops.mul_comm (Aops.mul c (Aops.inv b)) z]
  one_mul := by
    intro ⟨a, b⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Aops.one_mul]
  mul_one := by
    intro ⟨a, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Aops.mul_one]
    · simp only [↓reduceIte, Bool.false_eq_true, inv_one Aops.toGroupOps, Aops.mul_one]
  mul_inv := by
    intro ⟨a, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Aops.mul_inv]
    · simp only [↓reduceIte, Prod.mk.injEq, and_true]
      have hz_inv : Aops.inv z = z := inv_eq_of_mul_eq_one Aops.toGroupOps hz2
      rw [inv_mul_rev Aops.toGroupOps, hz_inv]
      calc Aops.mul (Aops.mul a (Aops.mul (Aops.inv a) z)) z
          = Aops.mul (Aops.mul (Aops.mul a (Aops.inv a)) z) z := by rw [← Aops.mul_assoc a (Aops.inv a) z]
        _ = Aops.mul z z := by rw [Aops.mul_inv, Aops.one_mul]
        _ = Aops.one := hz2
  inv_mul := by
    intro ⟨a, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Aops.inv_mul]
    · simp only [↓reduceIte, Prod.mk.injEq, and_true]
      calc Aops.mul (Aops.mul (Aops.mul z a) (Aops.inv a)) z
          = Aops.mul (Aops.mul z (Aops.mul a (Aops.inv a))) z := by rw [Aops.mul_assoc z a (Aops.inv a)]
        _ = Aops.mul z z := by rw [Aops.mul_inv, Aops.mul_one]
        _ = Aops.one := hz2

/- ============================================================================
   PART II: ZERO-CLASSICAL.CHOICE FINITE-CARDINALITY ENGINE OVER `Fin n`
   ============================================================================ -/

/-- Branch-free Bool-to-Nat conversion avoiding dependent Decidable motives. -/
def boolToNat : Bool → Nat
  | true => 1
  | false => 0

/-- Auxiliary prefix count of `P : Fin n → Bool` on `{0, ..., k - 1}` for `k ≤ n`. -/
def cardFinAux {n : Nat} (P : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => cardFinAux P k (Nat.le_of_succ_le hk) + boolToNat (P ⟨k, hk⟩)

/-- Exact finite cardinality `|{x : Fin n | P x = true}|` (0 imports, 0 axioms). -/
def cardFin {n : Nat} (P : Fin n → Bool) : Nat :=
  cardFinAux P n (Nat.le_refl n)

/-- Point update of a Boolean predicate on `Fin n`. -/
def updateFin {n : Nat} (P : Fin n → Bool) (i : Fin n) (v : Bool) : Fin n → Bool :=
  fun x => if x = i then v else P x

/-- Transposition on `Fin n` swapping `a` and `b`. -/
def swapFin {n : Nat} (a b x : Fin n) : Fin n :=
  if x = a then b else if x = b then a else x

/- ============================================================================
   PART III: END-TO-END FINITE-GROUP THEOREMS ON `GroupOps (Fin n)`
   ============================================================================ -/

end OrientedProductFreeDichotomy


