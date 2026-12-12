-- Prove2me | Definitions.hex_83.hex_0d.Def_NonAbelianSidonDichotomy_9E3VW3
-- name    : NonAbelianSidonDichotomy_9E3VW3
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-12T04:42:58.344214+00:00
-- url     : https://prove2.me/theorems/830d5f9c-b779-5711-bcee-f9148e230255
-- title:
--   Core Lean 4 Definitions for Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, an
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Product-Sidon-Trivial Groups** (`ARR-2026-6FBAMYYPW39E3VW3`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/NonAbelianSidonDichotomy.lean` ([AIRR.SCIENCE record `ARR-2026-6FBAMYYPW39E3VW3`](https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions, Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification of Strict Prod", AIRR.SCIENCE record ARR-2026-6FBAMYYPW39E3VW3, https://airr.science/papers/ARR-2026-6FBAMYYPW39E3VW3/ — lean/NonAbelianSidonDichotomy.lean (definitions)

/-
  Standalone zero-import, zero-sorry, zero-custom-axiom Lean 4.36.0 formalization for
  ARR-2026-6FBAMYYPW39E3VW3 (v2):
  Non-Abelian Sidon Sets in Finite Groups: Involution Obstructions,
  Generalized Dihedral Collapse, Dicyclic Separation, and Complete Classification
  of Strict Product-Sidon-Trivial Groups.

  25 public theorems (0 imports, 0 sorry, 0 warnings under -DwarningAsError=true;
  only standard Lean kernel axioms: 5 strictly 0-axiom, 10 [propext], 5 [propext, Quot.sound],
  and 5 [propext, Classical.choice, Quot.sound]):
    Part I   -- Abstract Group Interface & Finite-Cardinality Engine on Fin n
                (cardFin, cardFin_le_of_inj, cardFin_offdiag_pairs, cardFin_upper_tri_pairs,
                 odd_order_no_involution, odd_order_sq_surjective)
    Part II  -- Theorem 2.1: Universal Quotient Equivalence & Finite-Cardinality Obstructions
                1. lsidon_iff_rsidon (Theorem 2.1(1): L-Sidon <-> R-Sidon, 0 axioms)
                2. qsidon_two_sided_translate (Theorem 2.1(1): left/right translation invariance)
                3. qsidon_forbids_involution_quotient (Theorem 2.1(2): involution avoidance, 0 axioms)
                4. qsidon_involution_card_bound (Theorem 2.1(2): |A|(|A|-1)+1 <= |G| - i_2(G))
                5. psidon_square_injective (Theorem 2.1(3): square injectivity, 0 axioms)
                6. psidon_sq_card_bound (Theorem 2.1(3): |A| <= |Sq(G)|)
    Part III -- Theorem 3.1: Generalized Dihedral Collapse & Odd-Order Separation on Dih(H)
                7. dih_qsidon_single_coset (Theorem 3.1(1): single-coset collapse)
                8. dih_qsidon_translate_to_H (Theorem 3.1(1): exact cardinality transfer to H)
                9. dih_psidon_at_most_one_reflection (Theorem 3.1(2): |A cap sH| <= 1)
               10. dih_psidon_extension_iff (Theorem 3.1(2): B U {t} P-Sidon <-> B P-Sidon & 1 notin B*B)
               11. dih_odd_order_psidon_separation (Theorem 3.1(3): for all odd |H| >= 5,
                   every Sidon B <= H translates to B' with B' U {s} P-Sidon of size |B|+1 in Dih(H))
               12. dih_spsidon_bound_and_witness (Theorem 5.1(3) for Dih(H): |A| <= 2, witness if exp(H)>2)
    Part IV  -- Theorem 4.1: Generalized Dicyclic Groups Dic(H, z) & Dic_n (all n >= 2)
               13. dic_gen_qsidon_uv_iff (Theorem 4.1(1): exact (U, V) criterion in Dic(H, z) & Dic_n)
               14. dic_universal_qsidon_dominance (Theorem 4.1(2): sigma_Q(Dic_n) >= sigma_Q(Z_{2n}) + 1)
               15. dic_psidon_at_most_one_noncyclic (Theorem 4.1(3): |A cap xH| <= 1)
               16. dic_psidon_extension_iff (Theorem 4.1(3): exact P-Sidon extension criterion)
               17. dic_spsidon_bound_and_witness (Theorem 5.1(3) for Dic_n: |A| <= 2, witness for n >= 3)
    Part V   -- Theorem 5.1: Complete Classification of Strict Product-Sidon-Trivial Groups
               18. spsidon_pair_iff_noncomm_and_distinct_squares (Theorem 5.1(1): exact pair iff)
               19. sp1_structure_theorems (Theorem 5.1(2) Steps (a)-(c) with proved centrality & c != 1)
               20. sp1_steps_d_to_f_and_q8_iso (Theorem 5.1(2) Steps (d)-(f): centralizer index 2,
                   conjugacy class {x, xc}, injective Q_8 embedding, 4-coset decomposition,
                   and constructive finite-group direct-product isomorphism Q_8 x E ~= G with E elem-2!)
               21. sp1_q8_prod_elem2_trivial (Theorem 5.1(2) sufficiency: Q_8 x E has sigma_SP = 1)
    Part VI  -- In-Kernel Finite-Group Certificates
               22. q8_sidon_dichotomy_certified (Q_8: sigma_Q >= 3, |Sq|=2, sigma_SP=1)
               23. q8_z2_equality_certified (Q_8 x Z_2: {(1,0),(i,0),(j,0),(k,1)} attains 4*3+1=16-3, sigma_SP=1)
               24. dic6_dic10_gap2_certified (Dic_6 size-5 & Dic_10 size-6 +2 double-coset witnesses)
               25. a4_s4_spsidon_certified (A_4 size-3 & S_4 size-4 explicit SP-Sidon witnesses)
-/

namespace NonAbelianSidonDichotomy

/-! ## Part I: Abstract Group Interface & Finite-Cardinality Engine on `Fin n` -/

/-- Abstract group interface (0 imports, 0 axioms). -/
structure GroupOps (G : Type) where
  one : G
  mul : G → G → G
  inv : G → G
  mul_assoc : ∀ a b c : G, mul (mul a b) c = mul a (mul b c)
  one_mul   : ∀ a : G, mul one a = a
  mul_one   : ∀ a : G, mul a one = a
  mul_inv   : ∀ a : G, mul a (inv a) = one
  inv_mul   : ∀ a : G, mul (inv a) a = one

/-- Abstract abelian group interface. -/
structure AbGroupOps (H : Type) extends GroupOps H where
  mul_comm : ∀ a b : H, mul a b = mul b a

theorem mul_left_cancel {G : Type} (Gops : GroupOps G) {a b c : G}
    (h : Gops.mul a b = Gops.mul a c) : b = c := by
  have h1 := congrArg (Gops.mul (Gops.inv a)) h
  rw [← Gops.mul_assoc, ← Gops.mul_assoc, Gops.inv_mul, Gops.one_mul, Gops.one_mul] at h1
  exact h1

theorem inv_unique {G : Type} (Gops : GroupOps G) {a b : G}
    (h : Gops.mul a b = Gops.one) : b = Gops.inv a := by
  have h1 : Gops.mul a b = Gops.mul a (Gops.inv a) := by rw [h, Gops.mul_inv]
  exact mul_left_cancel Gops h1

theorem inv_one_eq {G : Type} (Gops : GroupOps G) :
    Gops.inv Gops.one = Gops.one :=
  (inv_unique Gops (Gops.one_mul Gops.one)).symm

theorem inv_mul_rev {G : Type} (Gops : GroupOps G) (a b : G) :
    Gops.inv (Gops.mul a b) = Gops.mul (Gops.inv b) (Gops.inv a) := by
  apply (inv_unique Gops _).symm
  rw [Gops.mul_assoc, ← Gops.mul_assoc b (Gops.inv b), Gops.mul_inv, Gops.one_mul, Gops.mul_inv]

theorem inv_inv_eq {G : Type} (Gops : GroupOps G) (a : G) :
    Gops.inv (Gops.inv a) = a := by
  apply (inv_unique Gops (Gops.inv_mul a)).symm

/-- Direct product of two groups. -/
def prodOps {G H : Type} (Gops : GroupOps G) (Hops : GroupOps H) : GroupOps (G × H) where
  one := (Gops.one, Hops.one)
  mul := fun ⟨g1, h1⟩ ⟨g2, h2⟩ => (Gops.mul g1 g2, Hops.mul h1 h2)
  inv := fun ⟨g, h⟩ => (Gops.inv g, Hops.inv h)
  mul_assoc := fun ⟨g1, h1⟩ ⟨g2, h2⟩ ⟨g3, h3⟩ => by
    simp only [Gops.mul_assoc, Hops.mul_assoc]
  one_mul := fun ⟨g, h⟩ => by simp only [Gops.one_mul, Hops.one_mul]
  mul_one := fun ⟨g, h⟩ => by simp only [Gops.mul_one, Hops.mul_one]
  mul_inv := fun ⟨g, h⟩ => by simp only [Gops.mul_inv, Hops.mul_inv]
  inv_mul := fun ⟨g, h⟩ => by simp only [Gops.inv_mul, Hops.inv_mul]

/-- Cyclic group Z_m on Fin m (for m > 0). -/
def zmodOps (m : Nat) (hm : m > 0) : AbGroupOps (Fin m) where
  one := ⟨0, hm⟩
  mul := fun a b => ⟨(a.val + b.val) % m, Nat.mod_lt _ hm⟩
  inv := fun a => ⟨(m - a.val) % m, Nat.mod_lt _ hm⟩
  mul_assoc := fun a b c => by
    apply Fin.ext
    change ((a.val + b.val) % m + c.val) % m = (a.val + (b.val + c.val) % m) % m
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  one_mul := fun a => by
    apply Fin.ext
    change (0 + a.val) % m = a.val
    rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  mul_one := fun a => by
    apply Fin.ext
    change (a.val + 0) % m = a.val
    rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  mul_inv := fun a => by
    apply Fin.ext
    change (a.val + (m - a.val) % m) % m = 0
    rw [Nat.add_mod_mod, Nat.add_sub_of_le (Nat.le_of_lt a.isLt), Nat.mod_self]
  inv_mul := fun a => by
    apply Fin.ext
    change ((m - a.val) % m + a.val) % m = 0
    rw [Nat.mod_add_mod, Nat.sub_add_cancel (Nat.le_of_lt a.isLt), Nat.mod_self]
  mul_comm := fun a b => by
    apply Fin.ext
    change (a.val + b.val) % m = (b.val + a.val) % m
    rw [Nat.add_comm]

/-! ### Finite-Cardinality Engine on `Fin n` -/

def countUpTo {n : Nat} (P : Fin n → Bool) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => countUpTo P k (Nat.le_of_succ_le hk) + if P ⟨k, hk⟩ then 1 else 0

def cardFin {n : Nat} (P : Fin n → Bool) : Nat :=
  countUpTo P n (Nat.le_refl n)

def sumUpTo {n : Nat} (f : Fin n → Nat) : (k : Nat) → k ≤ n → Nat
  | 0, _ => 0
  | k + 1, hk => sumUpTo f k (Nat.le_of_succ_le hk) + f ⟨k, hk⟩

def sumFin {n : Nat} (f : Fin n → Nat) : Nat :=
  sumUpTo f n (Nat.le_refl n)

def existsUpTo {n : Nat} (P : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => false
  | k + 1, hk => existsUpTo P k (Nat.le_of_succ_le hk) || P ⟨k, hk⟩

def existsFin {n : Nat} (P : Fin n → Bool) : Bool :=
  existsUpTo P n (Nat.le_refl n)

def allUpTo {n : Nat} (P : Fin n → Bool) : (k : Nat) → k ≤ n → Bool
  | 0, _ => true
  | k + 1, hk => allUpTo P k (Nat.le_of_succ_le hk) && P ⟨k, hk⟩

def allFin {n : Nat} (P : Fin n → Bool) : Bool :=
  allUpTo P n (Nat.le_refl n)

/-! ### Sum & Double-Index Cardinality Helpers -/

/-- Product encoding Fin (m * r) -> Fin m x Fin r and its cardinality identity. -/
def pairDecode {m r : Nat} (hr : r > 0) (idx : Fin (m * r)) : Fin m × Fin r :=
  (⟨idx.val / r, Nat.div_lt_of_lt_mul (Nat.lt_of_lt_of_eq idx.isLt (Nat.mul_comm m r))⟩,
   ⟨idx.val % r, Nat.mod_lt _ hr⟩)

/-! ## Part II: Theorem 2.1 -- Universal Quotient Equivalence & Finite-Cardinality Obstructions -/

/-- Universal Sidon predicates on an arbitrary subset A : G -> Prop of an abstract group G. -/
def IsLSidon {G : Type} (Gops : GroupOps G) (A : G → Prop) : Prop :=
  ∀ a b c d : G, A a → A b → A c → A d → a ≠ b → c ≠ d →
    Gops.mul a (Gops.inv b) = Gops.mul c (Gops.inv d) → a = c ∧ b = d

def IsRSidon {G : Type} (Gops : GroupOps G) (A : G → Prop) : Prop :=
  ∀ a b c d : G, A a → A b → A c → A d → a ≠ b → c ≠ d →
    Gops.mul (Gops.inv a) b = Gops.mul (Gops.inv c) d → a = c ∧ b = d

def IsPSidon {G : Type} (Gops : GroupOps G) (A : G → Prop) : Prop :=
  ∀ a b c d : G, A a → A b → A c → A d →
    Gops.mul a b = Gops.mul c d → (a = c ∧ b = d) ∨ (a = d ∧ b = c)

def IsSPSidon {G : Type} (Gops : GroupOps G) (A : G → Prop) : Prop :=
  ∀ a b c d : G, A a → A b → A c → A d →
    Gops.mul a b = Gops.mul c d → a = c ∧ b = d

def IsCentral {G : Type} (Gops : GroupOps G) (z : G) : Prop :=
  ∀ g : G, Gops.mul z g = Gops.mul g z

/-! ## Part III: Theorem 3.1 -- Generalized Dihedral Collapse & Odd-Order Separation -/

/-- Generalized dihedral group Dih(H) = H x Bool with (h1, false)*(h2, b2) = (h1*h2, b2)
    and (h1, true)*(h2, b2) = (h1*h2^{-1}, !b2). -/
def dihOps {H : Type} (Hops : AbGroupOps H) : GroupOps (H × Bool) where
  one := (Hops.one, false)
  mul := fun ⟨h1, b1⟩ ⟨h2, b2⟩ =>
    if b1 then (Hops.mul h1 (Hops.inv h2), !b2) else (Hops.mul h1 h2, b2)
  inv := fun ⟨h, b⟩ =>
    if b then (h, true) else (Hops.inv h, false)
  mul_assoc := by
    intro ⟨a, b1⟩ ⟨b, b2⟩ ⟨c, b3⟩
    cases b1 <;> cases b2 <;> cases b3
    · simp only [Bool.false_eq_true, ↓reduceIte, Hops.mul_assoc]
    · simp only [Bool.false_eq_true, ↓reduceIte, Hops.mul_assoc]
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_false, Hops.mul_assoc]
    · simp only [Bool.false_eq_true, ↓reduceIte, Bool.not_true, Hops.mul_assoc]
    · simp only [↓reduceIte, Bool.not_false, Bool.false_eq_true, inv_mul_rev Hops.toGroupOps, Hops.mul_assoc]
      have hc : Hops.mul (Hops.inv c) (Hops.inv b) = Hops.mul (Hops.inv b) (Hops.inv c) := Hops.mul_comm _ _
      rw [hc]
    · simp only [↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true, inv_mul_rev Hops.toGroupOps, Hops.mul_assoc]
      have hc : Hops.mul (Hops.inv c) (Hops.inv b) = Hops.mul (Hops.inv b) (Hops.inv c) := Hops.mul_comm _ _
      rw [hc]
    · simp only [↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        inv_mul_rev Hops.toGroupOps, inv_inv_eq Hops.toGroupOps, Hops.mul_assoc]
      have hcomm : Hops.mul (Hops.inv b) c = Hops.mul c (Hops.inv b) := Hops.mul_comm _ _
      rw [hcomm]
    · simp only [↓reduceIte, Bool.not_true, Bool.not_false, Bool.false_eq_true,
        inv_mul_rev Hops.toGroupOps, inv_inv_eq Hops.toGroupOps, Hops.mul_assoc]
      have hcomm : Hops.mul (Hops.inv b) c = Hops.mul c (Hops.inv b) := Hops.mul_comm _ _
      rw [hcomm]
  one_mul := by
    intro ⟨a, b⟩
    simp only [Bool.false_eq_true, ↓reduceIte, Hops.one_mul]
  mul_one := by
    intro ⟨a, b⟩
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Hops.mul_one]
    · have hone : Hops.inv Hops.one = Hops.one := inv_one_eq Hops.toGroupOps
      simp only [↓reduceIte, Bool.not_false, hone, Hops.mul_one]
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

/-- Constructive search for an upper-triangular factor pair (a, b) with a * b = z. -/
def findTriPairUpTo {m : Nat} (Hops : AbGroupOps (Fin m)) (hm0 : m > 0) (B : Fin m → Bool)
    (z : Fin m) : (k : Nat) → k ≤ m * m → Fin (m * m)
  | 0, _ => ⟨0, Nat.mul_pos hm0 hm0⟩
  | j + 1, hj =>
    let idx : Fin (m * m) := ⟨j, hj⟩
    let p := pairDecode hm0 idx
    if B p.1 && B p.2 && decide (p.2.val ≤ p.1.val) && (Hops.mul p.1 p.2 == z) then idx
    else findTriPairUpTo Hops hm0 B z j (Nat.le_of_succ_le hj)

/-! ## Part IV: Theorem 4.1 -- Generalized Dicyclic Groups `Dic(H, z)` & `Dic_n` (all n >= 2) -/

/-- Generalized dicyclic group Dic(H, z) on H x Bool for ANY abelian group H and involution z
    with z * z = 1: (u, false) = u, (v, true) = v * x with x^2 = z, x u x^{-1} = u^{-1}. -/
def dicGenOps {H : Type} (Hops : AbGroupOps H) (z : H) (hz2 : Hops.mul z z = Hops.one) :
    GroupOps (H × Bool) where
  one := (Hops.one, false)
  mul := fun ⟨u, b1⟩ ⟨v, b2⟩ =>
    if !b1 then (Hops.mul u v, b2)
    else if !b2 then (Hops.mul u (Hops.inv v), true)
    else (Hops.mul (Hops.mul u (Hops.inv v)) z, false)
  inv := fun ⟨u, b⟩ =>
    if !b then (Hops.inv u, false)
    else (Hops.mul u z, true)
  mul_assoc := by
    have hzinv : Hops.inv z = z := (inv_unique Hops.toGroupOps hz2).symm
    intro ⟨a, b1⟩ ⟨b, b2⟩ ⟨c, b3⟩
    cases b1 <;> cases b2 <;> cases b3
    · simp only [Bool.not_false, ↓reduceIte, Hops.mul_assoc]
    · simp only [Bool.not_false, ↓reduceIte, Hops.mul_assoc]
    · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Hops.mul_assoc]
    · simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, Hops.mul_assoc]
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        inv_mul_rev Hops.toGroupOps, Hops.mul_assoc]
      rw [Hops.mul_comm (Hops.inv c) (Hops.inv b)]
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        inv_mul_rev Hops.toGroupOps, Hops.mul_assoc]
      apply Prod.ext
      · apply congrArg (Hops.mul a)
        rw [← Hops.mul_assoc, ← Hops.mul_assoc, Hops.mul_comm (Hops.inv b) (Hops.inv c)]
      · rfl
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        inv_mul_rev Hops.toGroupOps, inv_inv_eq Hops.toGroupOps]
      apply Prod.ext
      · calc Hops.mul (Hops.mul (Hops.mul a (Hops.inv b)) z) c
            = Hops.mul (Hops.mul a (Hops.inv b)) (Hops.mul c z) := by
                rw [Hops.mul_assoc, Hops.mul_comm z c]
          _ = Hops.mul a (Hops.mul c (Hops.mul (Hops.inv b) z)) := by
                rw [Hops.mul_assoc a (Hops.inv b), ← Hops.mul_assoc (Hops.inv b) c z,
                    Hops.mul_comm (Hops.inv b) c, Hops.mul_assoc c (Hops.inv b) z]
          _ = Hops.mul (Hops.mul a (Hops.mul c (Hops.inv b))) z := by
                rw [← Hops.mul_assoc c (Hops.inv b) z, ← Hops.mul_assoc a (Hops.mul c (Hops.inv b)) z]
      · rfl
    · simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte,
        inv_mul_rev Hops.toGroupOps, inv_inv_eq Hops.toGroupOps, hzinv]
      apply Prod.ext
      · calc Hops.mul (Hops.mul (Hops.mul a (Hops.inv b)) z) c
            = Hops.mul a (Hops.mul z (Hops.mul (Hops.inv b) c)) := by
                rw [Hops.mul_assoc, Hops.mul_assoc, Hops.mul_comm (Hops.inv b) (Hops.mul z c),
                    Hops.mul_assoc z c (Hops.inv b), Hops.mul_comm c (Hops.inv b)]
          _ = Hops.mul a (Hops.mul z (Hops.mul c (Hops.inv b))) := by
                rw [Hops.mul_comm (Hops.inv b) c]
      · rfl
  one_mul := by
    intro ⟨a, b⟩
    simp only [Bool.not_false, ↓reduceIte, Hops.one_mul]
  mul_one := by
    have hone : Hops.inv Hops.one = Hops.one := inv_one_eq Hops.toGroupOps
    intro ⟨a, b⟩
    cases b <;> simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, ↓reduceIte, hone, Hops.mul_one]
  mul_inv := by
    have hzinv : Hops.inv z = z := (inv_unique Hops.toGroupOps hz2).symm
    intro ⟨a, b⟩
    cases b
    · simp only [Bool.not_false, ↓reduceIte, Hops.mul_inv]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, inv_mul_rev Hops.toGroupOps, hzinv]
      apply Prod.ext
      · calc Hops.mul (Hops.mul a (Hops.mul z (Hops.inv a))) z
            = Hops.mul (Hops.mul a (Hops.inv a)) (Hops.mul z z) := by
                rw [Hops.mul_comm z (Hops.inv a), ← Hops.mul_assoc a (Hops.inv a) z, Hops.mul_assoc]
          _ = Hops.one := by rw [Hops.mul_inv, hz2, Hops.one_mul]
      · rfl
  inv_mul := by
    intro ⟨a, b⟩
    cases b
    · simp only [Bool.not_false, ↓reduceIte, Hops.inv_mul]
    · simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply Prod.ext
      · calc Hops.mul (Hops.mul (Hops.mul a z) (Hops.inv a)) z
            = Hops.mul (Hops.mul a (Hops.inv a)) (Hops.mul z z) := by
                rw [Hops.mul_assoc a z (Hops.inv a), Hops.mul_comm z (Hops.inv a),
                    ← Hops.mul_assoc a (Hops.inv a) z, Hops.mul_assoc]
          _ = Hops.one := by rw [Hops.mul_inv, hz2, Hops.one_mul]
      · rfl

/-- Standard dicyclic group Dic_n of order 4n as Dic(Z_{2n}, n) for all n >= 2. -/
theorem z2n_half_sq (n : Nat) (hn : n ≥ 2) :
    (zmodOps (2 * n) (by omega)).mul ⟨n, by omega⟩ ⟨n, by omega⟩ = (zmodOps (2 * n) (by omega)).one := by
  apply Fin.ext
  change (n + n) % (2 * n) = 0
  have h : n + n = 2 * n := by omega
  rw [h, Nat.mod_self]

def dicOps (n : Nat) (hn : n ≥ 2) : GroupOps (Fin (2 * n) × Bool) :=
  dicGenOps (zmodOps (2 * n) (by omega)) ⟨n, by omega⟩ (z2n_half_sq n hn)

/-! ## Part V: Theorem 5.1 -- Complete Classification of Strict Product-Sidon-Trivial Groups -/

/-- Explicit Q_8 table on Fin 8: 0=+1, 1=-1, 2=+i, 3=-i, 4=+j, 5=-j, 6=+k, 7=-k. -/
def q8Mul (a b : Fin 8) : Fin 8 :=
  let ba := a.val / 2; let sa := a.val % 2
  let bb := b.val / 2; let sb := b.val % 2
  let (br, sr) :=
    match ba, bb with
    | 0, x => (x, 0) | x, 0 => (x, 0)
    | 1, 1 => (0, 1) | 1, 2 => (3, 0) | 1, 3 => (2, 1)
    | 2, 1 => (3, 1) | 2, 2 => (0, 1) | 2, 3 => (1, 0)
    | 3, 1 => (2, 0) | 3, 2 => (1, 1) | _, _ => (0, 1)
  ⟨(br * 2 + (sa + sb + sr) % 2) % 8, Nat.mod_lt _ (by decide)⟩

def q8Inv (a : Fin 8) : Fin 8 :=
  if a.val < 2 then a
  else if a.val % 2 = 0 then ⟨(a.val + 1) % 8, Nat.mod_lt _ (by decide)⟩
  else ⟨(a.val - 1) % 8, Nat.mod_lt _ (by decide)⟩

/-- Full GroupOps instance on Fin 8 realizing the quaternion group Q_8 (0 axioms). -/
def q8Ops : GroupOps (Fin 8) where
  one := ⟨0, by decide⟩
  mul := q8Mul
  inv := q8Inv
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_inv := by decide
  inv_mul := by decide

/-- Explicit Q_8 embedding Fin 8 -> G generated by any non-commuting pair (i, j) with c = i^2, k = ij. -/
def q8Embed {G : Type} (Gops : GroupOps G) (i j : G) : Fin 8 → G
  | ⟨0, _⟩ => Gops.one
  | ⟨1, _⟩ => Gops.mul i i
  | ⟨2, _⟩ => i
  | ⟨3, _⟩ => Gops.mul i (Gops.mul i i)
  | ⟨4, _⟩ => j
  | ⟨5, _⟩ => Gops.mul j (Gops.mul i i)
  | ⟨6, _⟩ => Gops.mul i j
  | ⟨7, _⟩ => Gops.mul (Gops.mul i j) (Gops.mul i i)
  | ⟨n + 8, h⟩ => absurd h (by omega)

/-- Constructive greedy F_2-complement of {1, c} inside the center Z(G) of a finite group Fin n. -/
def buildCenterComplement {n : Nat} (Gops : GroupOps (Fin n)) (c : Fin n) :
    (k : Nat) → k ≤ n → (Fin n → Bool)
  | 0, _ => fun z => z == Gops.one
  | k + 1, hk =>
    let E := buildCenterComplement Gops c k (Nat.le_of_succ_le hk)
    let t : Fin n := ⟨k, hk⟩
    let isCent := allFin (fun g => Gops.mul t g == Gops.mul g t)
    if isCent && !(E t) && !(E (Gops.mul t c)) then
      fun z => E z || E (Gops.mul t z)
    else E

/-! ## Part VI: In-Kernel Finite-Group Certificates -/

/-- Explicit Z_2 = Bool group instance for Q_8 x Z_2. -/
def z2BoolOps : AbGroupOps Bool where
  one := false
  mul := xor
  inv := id
  mul_assoc := by decide
  one_mul := by decide
  mul_one := by decide
  mul_inv := by decide
  inv_mul := by decide
  mul_comm := by decide

def q8z2Wit : Fin 4 → Fin 8 × Bool
  | ⟨0, _⟩ => (⟨0, by decide⟩, false)
  | ⟨1, _⟩ => (⟨2, by decide⟩, false)
  | ⟨2, _⟩ => (⟨4, by decide⟩, false)
  | ⟨3, _⟩ => (⟨6, by decide⟩, true)

def dic6Wit : Fin 5 → Fin 12 × Bool
  | ⟨0, _⟩ => (⟨0, by decide⟩, false)
  | ⟨1, _⟩ => (⟨1, by decide⟩, false)
  | ⟨2, _⟩ => (⟨5, by decide⟩, false)
  | ⟨3, _⟩ => (⟨0, by decide⟩, true)
  | ⟨4, _⟩ => (⟨3, by decide⟩, true)

def dic10Wit : Fin 6 → Fin 20 × Bool
  | ⟨0, _⟩ => (⟨0, by decide⟩, false)
  | ⟨1, _⟩ => (⟨1, by decide⟩, false)
  | ⟨2, _⟩ => (⟨3, by decide⟩, false)
  | ⟨3, _⟩ => (⟨7, by decide⟩, false)
  | ⟨4, _⟩ => (⟨0, by decide⟩, true)
  | ⟨5, _⟩ => (⟨5, by decide⟩, true)

/-- Explicit permutation representation of S_4 (and A_4) on Fin 4 -> Fin 4. -/
def Perm4 := Fin 4 → Fin 4

def p4Comp (p q : Perm4) : Perm4 := fun i => p (q i)

def p4Eq (p q : Perm4) : Bool :=
  (p ⟨0, by decide⟩ == q ⟨0, by decide⟩) &&
  (p ⟨1, by decide⟩ == q ⟨1, by decide⟩) &&
  (p ⟨2, by decide⟩ == q ⟨2, by decide⟩) &&
  (p ⟨3, by decide⟩ == q ⟨3, by decide⟩)

def mkP4 (a b c d : Fin 4) : Perm4
  | ⟨0, _⟩ => a
  | ⟨1, _⟩ => b
  | ⟨2, _⟩ => c
  | ⟨3, _⟩ => d

def isPerm4 (p : Perm4) : Bool :=
  allFin (fun y => existsFin (fun x => p x == y))

def isEvenPerm4 (p : Perm4) : Bool :=
  let invs :=
    (if (p ⟨0, by decide⟩).val > (p ⟨1, by decide⟩).val then 1 else 0) +
    (if (p ⟨0, by decide⟩).val > (p ⟨2, by decide⟩).val then 1 else 0) +
    (if (p ⟨0, by decide⟩).val > (p ⟨3, by decide⟩).val then 1 else 0) +
    (if (p ⟨1, by decide⟩).val > (p ⟨2, by decide⟩).val then 1 else 0) +
    (if (p ⟨1, by decide⟩).val > (p ⟨3, by decide⟩).val then 1 else 0) +
    (if (p ⟨2, by decide⟩).val > (p ⟨3, by decide⟩).val then 1 else 0)
  invs % 2 == 0

/-- Certified 3-element SP-Sidon witness in A_4: (0,2,3,1), (1,0,3,2), (1,3,2,0) (9 distinct products). -/
def a4Wit : Fin 3 → Perm4
  | ⟨0, _⟩ => mkP4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩
  | ⟨1, _⟩ => mkP4 ⟨1, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩
  | ⟨2, _⟩ => mkP4 ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩

/-- Certified 4-element SP-Sidon witness in S_4: (0,1,3,2), (0,2,3,1), (1,2,0,3), (1,3,0,2) (16 distinct products). -/
def s4Wit : Fin 4 → Perm4
  | ⟨0, _⟩ => mkP4 ⟨0, by decide⟩ ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨2, by decide⟩
  | ⟨1, _⟩ => mkP4 ⟨0, by decide⟩ ⟨2, by decide⟩ ⟨3, by decide⟩ ⟨1, by decide⟩
  | ⟨2, _⟩ => mkP4 ⟨1, by decide⟩ ⟨2, by decide⟩ ⟨0, by decide⟩ ⟨3, by decide⟩
  | ⟨3, _⟩ => mkP4 ⟨1, by decide⟩ ⟨3, by decide⟩ ⟨0, by decide⟩ ⟨2, by decide⟩

/-! ## Axiom Audit Prints -/

end NonAbelianSidonDichotomy


