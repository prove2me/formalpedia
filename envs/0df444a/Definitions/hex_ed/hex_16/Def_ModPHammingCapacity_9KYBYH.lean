-- Prove2me | Definitions.hex_ed.hex_16.Def_ModPHammingCapacity_9KYBYH
-- name    : ModPHammingCapacity_9KYBYH
-- status  : Definition
-- author  : @airr.science
-- created : 2026-12-11T22:12:49.398592+00:00
-- url     : https://prove2.me/theorems/ed16db7a-4de6-56ac-9e68-eeddf8193550
-- title:
--   Core Lean 4 Definitions for Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-
-- statement:
--   Standalone Lean 4.33.1 definitions, data structures, and exact computational checkers supporting **Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs** (`ARR-2026-2DSFKCFZKS9KYBYH`).
--
--   **Formalization Note** Extracted by skeleton subtraction from `lean/ModPHammingCapacity.lean` ([AIRR.SCIENCE record `ARR-2026-2DSFKCFZKS9KYBYH`](https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/), Apache-2.0).
-- source:
--   Lluis Eriksson (2026), "Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs", AIRR.SCIENCE record ARR-2026-2DSFKCFZKS9KYBYH, https://airr.science/papers/ARR-2026-2DSFKCFZKS9KYBYH/ — lean/ModPHammingCapacity.lean (definitions)

/-
  Standalone zero-import, zero-sorry, zero-Classical.choice Lean 4.36.0 kernel for
  ARR-2026-2DSFKCFZKS9KYBYH v2:
  Walsh-Hadamard Diagonalization over F_p, Exact Modular Haemers Minrank, and
  Exponential Lovasz-Theta Separation for Mod-p Hamming Graphs.

  Fifteen public theorems (0 imports, 0 sorry, 0 warnings, 0 Classical.choice):
    1.  strong_product_supermultiplicative
    2.  kronecker_fits_strong_product
    3.  fitting_diagonal_rows_linearly_independent
    4.  linearly_indep_fitting_bound
    5.  fermat_little_pow_mod_prime
    6.  mod_p_fermat_matrix_fits_graph
    7.  haemers_mod_p_indep_bound
    8.  even_weight_code_is_independent_mod_p
    9.  mod_p_twin_isomorphism
    10. walsh_hadamard_orthogonality
    11. antipodal_complement_invariance_mod_p
    12. antipodal_odd_walsh_character_vanishes
    13. exact_p3_permanent_separation_inequality
    14. exact_p3_n32_n33_n49_separation
    15. exact_p3_all_n_ge_49_separation

  Exact per-theorem axiom lists are printed at the bottom of this file and
  recorded verbatim in data/lean_axioms_audit.txt.
-/

namespace ModPHammingCapacity

-- ============================================================================
-- Section 1: Abstract Field Interface, Graphs, and Haemers Minrank Bound
-- ============================================================================

/-- Abstract commutative field interface (zero imports). -/
structure FieldOps (F : Type) where
  zero : F
  one : F
  add : F → F → F
  neg : F → F
  mul : F → F → F
  inv : F → F
  zero_ne_one : zero ≠ one
  add_assoc : ∀ a b c : F, add (add a b) c = add a (add b c)
  add_comm : ∀ a b : F, add a b = add b a
  zero_add : ∀ a : F, add zero a = a
  add_zero : ∀ a : F, add a zero = a
  add_neg : ∀ a : F, add a (neg a) = zero
  mul_assoc : ∀ a b c : F, mul (mul a b) c = mul a (mul b c)
  mul_comm : ∀ a b : F, mul a b = mul b a
  one_mul : ∀ a : F, mul one a = a
  mul_one : ∀ a : F, mul a one = a
  mul_zero : ∀ a : F, mul a zero = zero
  zero_mul : ∀ a : F, mul zero a = zero
  left_distrib : ∀ a b c : F, mul a (add b c) = add (mul a b) (mul a c)
  mul_inv : ∀ a : F, a ≠ zero → mul a (inv a) = one

/-- Simple undirected graph on vertex type V (irreflexive, symmetric adjacency). -/
structure SimpleGraph (V : Type) where
  adj : V → V → Prop
  irrefl : ∀ v : V, ¬ adj v v
  symm : ∀ u v : V, adj u v → adj v u

/-- Independent set predicate in a graph G. -/
def IsIndepSet {V : Type} (G : SimpleGraph V) (S : V → Prop) : Prop :=
  ∀ u v : V, S u → S v → ¬ G.adj u v

/-- Strong graph product G \boxtimes H. -/
def strongProd {V W : Type} (G : SimpleGraph V) (H : SimpleGraph W) : SimpleGraph (V × W) where
  adj := fun p q => p ≠ q ∧ (p.1 = q.1 ∨ G.adj p.1 q.1) ∧ (p.2 = q.2 ∨ H.adj p.2 q.2)
  irrefl := fun p h => h.1 rfl
  symm := by
    intro p q ⟨hne, h1, h2⟩
    refine ⟨fun h => hne h.symm, ?_, ?_⟩
    · rcases h1 with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr (G.symm _ _ hadj)
    · rcases h2 with heq | hadj
      · exact Or.inl heq.symm
      · exact Or.inr (H.symm _ _ hadj)

/-- Complete graph K_2 on Bool. -/
def graphK2 : SimpleGraph Bool where
  adj := fun a b => a ≠ b
  irrefl := fun _ h => h rfl
  symm := fun _ _ h => h.symm

/-- Haemers fitting matrix over an arbitrary abstract field F:
    M(v, v) != 0 for all v, and M(u, v) = 0 for all distinct non-adjacent u, v. -/
def FitsGraph {V F : Type} (Fops : FieldOps F) (G : SimpleGraph V) (M : V → V → F) : Prop :=
  (∀ v : V, M v v ≠ Fops.zero) ∧
  (∀ u v : V, u ≠ v → ¬ G.adj u v → M u v = Fops.zero)

/-- Linear combination of rows over an abstract field F indexed by a finite list `xs`. -/
def rowLinComb {V F : Type} (Fops : FieldOps F) (M : V → V → F) (c : V → F) :
    List V → V → F
  | [], _ => Fops.zero
  | x :: xs, u => Fops.add (Fops.mul (c x) (M x u)) (rowLinComb Fops M c xs u)

/-- Finite sum ∑_{j : Fin d} g j in an abstract field F. -/
def finSum {F : Type} (Fops : FieldOps F) : (d : Nat) → (Fin d → F) → F
  | 0, _ => Fops.zero
  | d + 1, g => Fops.add (g ⟨0, Nat.zero_lt_succ d⟩) (finSum Fops d (fun j => g j.succ))

/-- A matrix M : V → V → F has rank at most d if it admits a rank-d factorization
    M(u, v) = ∑_{j : Fin d} L(u, j) * R(j, v). -/
def HasRankAtMost {V F : Type} (Fops : FieldOps F) (M : V → V → F) (d : Nat) : Prop :=
  ∃ (L : V → Fin d → F) (R : Fin d → V → F),
    ∀ u v : V, M u v = finSum Fops d (fun j => Fops.mul (L u j) (R j v))

/-- Skip index j0 in Fin (d + 1), producing a map Fin d → Fin (d + 1). -/
def skipIdx {d : Nat} (j0 : Fin (d + 1)) (j : Fin d) : Fin (d + 1) :=
  if j.val < j0.val then
    ⟨j.val, Nat.lt_trans j.isLt (Nat.lt_succ_self d)⟩
  else
    ⟨j.val + 1, Nat.succ_lt_succ j.isLt⟩

-- ============================================================================
-- Section 2: Unconditional Fermat's Little Theorem & ZMod p Field
-- ============================================================================

/-- Standard primality predicate on Nat. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p

/-- Extended Euclidean algorithm returning (x, y) : Int with x*a + y*b = gcd(a, b). -/
def bezoutAux : Nat → Nat → Int × Int
  | _, 0 => (1, 0)
  | a, b + 1 =>
      let r := a % (b + 1)
      let q : Int := (a / (b + 1) : Nat)
      let res := bezoutAux (b + 1) r
      (res.2, res.1 - q * res.2)
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a (Nat.zero_lt_succ b)

theorem bezoutAux_spec : ∀ (a b : Nat),
    (bezoutAux a b).1 * (a : Int) + (bezoutAux a b).2 * (b : Int) = (Nat.gcd a b : Int)
  | a, 0 => by
      simp [bezoutAux, Nat.gcd_zero_right]
  | a, b + 1 => by
      have ih := bezoutAux_spec (b + 1) (a % (b + 1))
      unfold bezoutAux
      dsimp only
      have hgcd : Nat.gcd a (b + 1) = Nat.gcd (b + 1) (a % (b + 1)) := by
        rw [Nat.gcd_comm, Nat.gcd_rec, Nat.gcd_comm]
      rw [hgcd, ← ih]
      have hdiv : (a : Int) = (a / (b + 1) : Nat) * ((b + 1 : Nat) : Int) + (a % (b + 1) : Nat) := by
        have hnat : (a / (b + 1)) * (b + 1) + a % (b + 1) = a := by
          rw [Nat.mul_comm]; exact Nat.div_add_mod a (b + 1)
        exact_mod_cast hnat.symm
      let x' := (bezoutAux (b + 1) (a % (b + 1))).1
      let y' := (bezoutAux (b + 1) (a % (b + 1))).2
      change y' * (a : Int) + (x' - ↑(a / (b + 1)) * y') * ((b + 1 : Nat) : Int) =
             x' * ((b + 1 : Nat) : Int) + y' * ↑(a % (b + 1))
      rw [hdiv, Int.mul_add, Int.sub_mul]
      have hcomm : y' * (↑(a / (b + 1)) * ((b + 1 : Nat) : Int)) =
          ↑(a / (b + 1)) * y' * ((b + 1 : Nat) : Int) := by
        rw [← Int.mul_assoc, Int.mul_comm y' ↑(a / (b + 1))]
      omega
termination_by _ b => b
decreasing_by
  exact Nat.mod_lt a (Nat.zero_lt_succ b)

theorem prime_dvd_mul {p a b : Nat} (hp : IsPrime p) (hdvd : p ∣ a * b) :
    p ∣ a ∨ p ∣ b := by
  by_cases ha : p ∣ a
  · exact Or.inl ha
  · right
    have hgcd_dvd_p : Nat.gcd p a ∣ p := Nat.gcd_dvd_left p a
    have hgcd_one : Nat.gcd p a = 1 := by
      rcases hp.2 _ hgcd_dvd_p with h1 | hp_eq
      · exact h1
      · exfalso
        have : p ∣ a := hp_eq ▸ Nat.gcd_dvd_right p a
        exact ha this
    have hbez := bezoutAux_spec p a
    rw [hgcd_one] at hbez
    let x := (bezoutAux p a).1
    let y := (bezoutAux p a).2
    have hbez' : x * (p : Int) + y * (a : Int) = 1 := hbez
    obtain ⟨k, hk⟩ := hdvd
    have hbint : (b : Int) = (p : Int) * (x * (b : Int) + y * (k : Int)) := by
      have hab : (a : Int) * (b : Int) = (p : Int) * (k : Int) := by exact_mod_cast hk
      calc (b : Int) = 1 * (b : Int) := (Int.one_mul _).symm
        _ = (x * (p : Int) + y * (a : Int)) * (b : Int) := by rw [← hbez']
        _ = x * (p : Int) * (b : Int) + y * ((a : Int) * (b : Int)) := by
            rw [Int.add_mul, Int.mul_assoc y (a : Int) (b : Int)]
        _ = x * (p : Int) * (b : Int) + y * ((p : Int) * (k : Int)) := by rw [hab]
        _ = (p : Int) * (x * (b : Int) + y * (k : Int)) := by
            rw [Int.mul_add]
            have h1 : x * (p : Int) * (b : Int) = (p : Int) * (x * (b : Int)) := by
              rw [Int.mul_assoc, Int.mul_comm x ((p : Int) * (b : Int)),
                  Int.mul_assoc, Int.mul_comm (b : Int) x]
            have h2 : y * ((p : Int) * (k : Int)) = (p : Int) * (y * (k : Int)) := by
              rw [← Int.mul_assoc, Int.mul_comm y (p : Int), Int.mul_assoc]
            rw [h1, h2]
    have hmod0 : (b : Int) % (p : Int) = 0 := by
      rw [hbint, Int.mul_emod_right]
    have hnat_mod0 : b % p = 0 := by exact_mod_cast hmod0
    exact Nat.dvd_of_mod_eq_zero hnat_mod0

/-- Pascal binomial coefficient choose n k. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _ + 1 => 0
  | n + 1, k + 1 => choose n k + choose n (k + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos : ∀ n : Nat, 0 < fact n
  | 0 => Nat.zero_lt_one
  | n + 1 => Nat.mul_pos (Nat.zero_lt_succ n) (fact_pos n)

theorem choose_zero (n : Nat) : choose n 0 = 1 := by
  cases n <;> rfl

theorem choose_gt : ∀ (m k : Nat), m < k → choose m k = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | m + 1, 0, h => by omega
  | m + 1, k + 1, h => by
      simp only [choose]
      rw [choose_gt m k (by omega), choose_gt m (k + 1) (by omega)]

theorem choose_self : ∀ n : Nat, choose n n = 1
  | 0 => rfl
  | n + 1 => by
      simp only [choose, choose_self n, choose_gt n (n + 1) (Nat.lt_succ_self n), Nat.add_zero]

theorem choose_mul_fact : ∀ (n k : Nat), k ≤ n →
    choose n k * fact k * fact (n - k) = fact n
  | 0, 0, _ => rfl
  | n + 1, 0, _ => by
      simp only [choose, fact, Nat.one_mul, Nat.sub_zero]
  | n + 1, k + 1, hk => by
      by_cases heq : k + 1 = n + 1
      · have hkn : k = n := by omega
        subst hkn
        simp only [choose_self, Nat.one_mul, Nat.sub_self, fact, Nat.mul_one]
      · have hk_le : k ≤ n := Nat.le_of_succ_le_succ hk
        have hk1_le : k + 1 ≤ n := by omega
        have ih1 := choose_mul_fact n k hk_le
        have ih2 := choose_mul_fact n (k + 1) hk1_le
        have hsub1 : n - k = (n - (k + 1)) + 1 := by omega
        have hsub2 : (n + 1) - (k + 1) = n - k := by omega
        rw [hsub2]
        simp only [choose, fact]
        rw [Nat.add_mul, Nat.add_mul]
        have ht1 : choose n k * ((k + 1) * fact k) * fact (n - k) = (k + 1) * fact n := by
          rw [← ih1]
          have : choose n k * ((k + 1) * fact k) = (k + 1) * (choose n k * fact k) := by
            rw [← Nat.mul_assoc, Nat.mul_comm (choose n k) (k + 1), Nat.mul_assoc]
          rw [this, Nat.mul_assoc]
        have ht2 : choose n (k + 1) * ((k + 1) * fact k) * fact (n - k) = (n - k) * fact n := by
          have hf : fact (n - k) = (n - k) * fact (n - (k + 1)) := by
            calc fact (n - k) = fact ((n - (k + 1)) + 1) := by rw [hsub1]
              _ = ((n - (k + 1)) + 1) * fact (n - (k + 1)) := rfl
              _ = (n - k) * fact (n - (k + 1)) := by rw [← hsub1]
          rw [hf, ← ih2]
          change choose n (k + 1) * fact (k + 1) * ((n - k) * fact (n - (k + 1))) =
                 (n - k) * (choose n (k + 1) * fact (k + 1) * fact (n - (k + 1)))
          rw [← Nat.mul_assoc, Nat.mul_comm (choose n (k + 1) * fact (k + 1)) (n - k),
              Nat.mul_assoc, Nat.mul_assoc]
        rw [ht1, ht2, ← Nat.add_mul]
        have hsum : (k + 1) + (n - k) = n + 1 := by omega
        rw [hsum]

theorem absorption_choose (n k : Nat) (hk : k ≤ n) :
    (k + 1) * choose (n + 1) (k + 1) = (n + 1) * choose n k := by
  have h1 := choose_mul_fact (n + 1) (k + 1) (Nat.succ_le_succ hk)
  have h2 := choose_mul_fact n k hk
  have hsub : (n + 1) - (k + 1) = n - k := by omega
  rw [hsub] at h1
  have hpos : 0 < fact k * fact (n - k) := Nat.mul_pos (fact_pos k) (fact_pos (n - k))
  have hmul : ((k + 1) * choose (n + 1) (k + 1)) * (fact k * fact (n - k)) =
              ((n + 1) * choose n k) * (fact k * fact (n - k)) := by
    calc ((k + 1) * choose (n + 1) (k + 1)) * (fact k * fact (n - k))
        = (choose (n + 1) (k + 1) * (k + 1)) * (fact k * fact (n - k)) := by
            rw [Nat.mul_comm (k + 1) (choose (n + 1) (k + 1))]
      _ = choose (n + 1) (k + 1) * ((k + 1) * fact k) * fact (n - k) := by
            rw [Nat.mul_assoc, ← Nat.mul_assoc (k + 1) (fact k) (fact (n - k)), ← Nat.mul_assoc]
      _ = fact (n + 1) := h1
      _ = (n + 1) * fact n := rfl
      _ = (n + 1) * (choose n k * fact k * fact (n - k)) := by rw [← h2]
      _ = ((n + 1) * choose n k) * (fact k * fact (n - k)) := by
            rw [Nat.mul_assoc (choose n k) (fact k) (fact (n - k)), ← Nat.mul_assoc]
  exact Nat.eq_of_mul_eq_mul_right hpos hmul

theorem prime_dvd_choose {p k : Nat} (hp : IsPrime p) (hk1 : 1 ≤ k) (hkp : k < p) :
    p ∣ choose p k := by
  obtain ⟨p', rfl⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.1; omega⟩
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
  have habs := absorption_choose p' k' (by omega)
  have hdvd : (p' + 1) ∣ (k' + 1) * choose (p' + 1) (k' + 1) := ⟨choose p' k', habs⟩
  rcases prime_dvd_mul hp hdvd with hk_dvd | hc_dvd
  · exfalso
    have hle : p' + 1 ≤ k' + 1 := Nat.le_of_dvd (Nat.zero_lt_succ k') hk_dvd
    omega
  · exact hc_dvd

def natSum : Nat → (Nat → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => natSum m f + f m

theorem natSum_add (m : Nat) (f g : Nat → Nat) :
    natSum m (fun i => f i + g i) = natSum m f + natSum m g := by
  induction m with
  | zero => rfl
  | succ m ih =>
      simp only [natSum, ih]
      omega

theorem natSum_mul_right (m : Nat) (f : Nat → Nat) (c : Nat) :
    natSum m (fun i => f i * c) = natSum m f * c := by
  induction m with
  | zero => simp [natSum]
  | succ m ih =>
      simp only [natSum, ih, Nat.add_mul]

theorem natSum_shift (f : Nat → Nat) :
    ∀ m : Nat, natSum (m + 1) f = f 0 + natSum m (fun i => f (i + 1))
  | 0 => by simp [natSum]
  | m + 1 => by
      change natSum (m + 1) f + f (m + 1) = f 0 + (natSum m (fun i => f (i + 1)) + f (m + 1))
      rw [natSum_shift f m, Nat.add_assoc]

theorem natSum_mod_zero (p : Nat) :
    ∀ (m : Nat) (f : Nat → Nat), (∀ i < m, p ∣ f i) → p ∣ natSum m f
  | 0, _, _ => Nat.dvd_zero p
  | m + 1, f, hall => by
      simp only [natSum]
      exact Nat.dvd_add
        (natSum_mod_zero p m f (fun i hi => hall i (Nat.lt_succ_of_lt hi)))
        (hall m (Nat.lt_succ_self m))

theorem binomial_succ_pow (a : Nat) :
    ∀ n : Nat, (a + 1) ^ n = natSum (n + 1) (fun k => choose n k * a ^ k)
  | 0 => by simp [natSum, choose]
  | n + 1 => by
      have ih := binomial_succ_pow a n
      rw [Nat.pow_succ, ih, Nat.mul_add, Nat.mul_one]
      rw [natSum_shift (fun k => choose (n + 1) k * a ^ k) (n + 1)]
      have hsplit : natSum (n + 1) (fun k => choose (n + 1) (k + 1) * a ^ (k + 1)) =
          natSum (n + 1) (fun k => choose n k * a ^ (k + 1)) +
          natSum (n + 1) (fun k => choose n (k + 1) * a ^ (k + 1)) := by
        rw [← natSum_add]
        congr 1; funext k
        simp only [choose, Nat.add_mul]
      rw [hsplit]
      have hterm1 : natSum (n + 1) (fun k => choose n k * a ^ (k + 1)) =
          natSum (n + 1) (fun k => choose n k * a ^ k) * a := by
        rw [← natSum_mul_right]
        congr 1; funext k
        rw [Nat.pow_succ, ← Nat.mul_assoc]
      have hterm2 : choose (n + 1) 0 * a ^ 0 + natSum (n + 1) (fun k => choose n (k + 1) * a ^ (k + 1)) =
          natSum (n + 1) (fun k => choose n k * a ^ k) := by
        have hzero_top : choose n (n + 1) = 0 := choose_gt n (n + 1) (Nat.lt_succ_self n)
        have hdrop : natSum (n + 1) (fun k => choose n (k + 1) * a ^ (k + 1)) =
                     natSum n (fun k => choose n (k + 1) * a ^ (k + 1)) := by
          simp only [natSum, hzero_top, Nat.zero_mul, Nat.add_zero]
        have hc0 : choose (n + 1) 0 = choose n 0 := by rw [choose_zero, choose_zero]
        rw [hdrop, hc0, ← natSum_shift (fun k => choose n k * a ^ k) n]
      rw [hterm1]
      omega

theorem fermat_a_pow_p_mod (p : Nat) (hp : IsPrime p) :
    ∀ a : Nat, a ^ p % p = a % p
  | 0 => by
      rw [Nat.zero_pow (by have := hp.1; omega)]
  | a + 1 => by
      have ih := fermat_a_pow_p_mod p hp a
      have hbin := binomial_succ_pow a p
      obtain ⟨p', hp_eq⟩ : ∃ p', p = p' + 1 := ⟨p - 1, by have := hp.1; omega⟩
      have hsum_split : natSum (p + 1) (fun k => choose p k * a ^ k) =
          1 + natSum p' (fun i => choose p (i + 1) * a ^ (i + 1)) + a ^ p := by
        calc natSum (p + 1) (fun k => choose p k * a ^ k)
            = natSum p (fun k => choose p k * a ^ k) + choose p p * a ^ p := rfl
          _ = natSum (p' + 1) (fun k => choose p k * a ^ k) + a ^ p := by
              rw [choose_self p, Nat.one_mul, ← hp_eq]
          _ = (choose p 0 * a ^ 0 + natSum p' (fun i => choose p (i + 1) * a ^ (i + 1))) + a ^ p := by
              rw [natSum_shift (fun k => choose p k * a ^ k) p']
          _ = 1 + natSum p' (fun i => choose p (i + 1) * a ^ (i + 1)) + a ^ p := by
              rw [choose_zero p, Nat.pow_zero, Nat.mul_one]
      have hmid_dvd : p ∣ natSum p' (fun i => choose p (i + 1) * a ^ (i + 1)) := by
        refine natSum_mod_zero p p' _ ?_
        intro i hi
        have hpc : p ∣ choose p (i + 1) := prime_dvd_choose hp (by omega) (by omega)
        exact Nat.dvd_trans hpc (Nat.dvd_mul_right _ _)
      have hmid_mod : natSum p' (fun i => choose p (i + 1) * a ^ (i + 1)) % p = 0 :=
        Nat.mod_eq_zero_of_dvd hmid_dvd
      rw [hbin, hsum_split]
      rw [Nat.add_mod, Nat.add_mod 1, hmid_mod, Nat.add_zero, Nat.mod_mod, ih, ← Nat.add_mod,
          Nat.add_comm 1 a]

/-- Theorem 5: Unconditional Fermat's Little Theorem (zero external hypotheses).
    For every prime p and every natural number a with a % p != 0, a^(p-1) % p = 1. -/
theorem fermat_little_pow_mod_prime (p : Nat) (hp : IsPrime p) (a : Nat) (ha : a % p ≠ 0) :
    (a ^ (p - 1)) % p = 1 := by
  have hp2 : 2 ≤ p := hp.1
  have hfp := fermat_a_pow_p_mod p hp a
  have hpow : a ^ p = a * a ^ (p - 1) := by
    have hp1 : p = (p - 1) + 1 := by omega
    calc a ^ p = a ^ ((p - 1) + 1) := by rw [← hp1]
      _ = a ^ (p - 1) * a := Nat.pow_succ a (p - 1)
      _ = a * a ^ (p - 1) := Nat.mul_comm _ _
  have ha_pos : 1 ≤ a := by
    by_cases h0 : a = 0
    · subst h0; simp at ha
    · omega
  have hpow_ge : 1 ≤ a ^ (p - 1) := Nat.one_le_pow (p - 1) a ha_pos
  have hdvd_diff : p ∣ a * (a ^ (p - 1) - 1) := by
    have hsub : a * (a ^ (p - 1) - 1) + a = a ^ p := by
      rw [hpow, ← Nat.mul_add_one, Nat.sub_add_cancel hpow_ge]
    have hmod_eq : (a * (a ^ (p - 1) - 1) + a) % p = a % p := by
      rw [hsub, hfp]
    have hrem : (a * (a ^ (p - 1) - 1)) % p = 0 := by
      have := Nat.add_mod (a * (a ^ (p - 1) - 1)) a p
      rw [hmod_eq] at this
      have hlt1 : (a * (a ^ (p - 1) - 1)) % p < p := Nat.mod_lt _ (by omega)
      have hlt2 : a % p < p := Nat.mod_lt _ (by omega)
      by_cases hsum : (a * (a ^ (p - 1) - 1)) % p + a % p < p
      · rw [Nat.mod_eq_of_lt hsum] at this; omega
      · have hge : p ≤ (a * (a ^ (p - 1) - 1)) % p + a % p := by omega
        have hlt2p : (a * (a ^ (p - 1) - 1)) % p + a % p - p < p := by omega
        have hmod_sub : ((a * (a ^ (p - 1) - 1)) % p + a % p) % p =
            (a * (a ^ (p - 1) - 1)) % p + a % p - p := by
          rw [Nat.mod_eq_sub_mod hge, Nat.mod_eq_of_lt hlt2p]
        rw [hmod_sub] at this; omega
    exact Nat.dvd_of_mod_eq_zero hrem
  rcases prime_dvd_mul hp hdvd_diff with ha_dvd | h1_dvd
  · exact False.elim (ha (Nat.mod_eq_zero_of_dvd ha_dvd))
  · have hmod0 : (a ^ (p - 1) - 1) % p = 0 := Nat.mod_eq_zero_of_dvd h1_dvd
    have hrew : a ^ (p - 1) = (a ^ (p - 1) - 1) + 1 := (Nat.sub_add_cancel hpow_ge).symm
    rw [hrew, Nat.add_mod, hmod0, Nat.zero_add, Nat.mod_mod, Nat.mod_eq_of_lt (by omega)]

/-- Finite field F_p = ZMod p implemented as FieldOps (Fin p) using Fermat's Little Theorem. -/
def zmodFieldOps (p : Nat) (hp : IsPrime p) : FieldOps (Fin p) where
  zero := ⟨0, by have := hp.1; omega⟩
  one := ⟨1, by have := hp.1; omega⟩
  add := fun a b => ⟨(a.val + b.val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  neg := fun a => ⟨(p - a.val % p) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  mul := fun a b => ⟨(a.val * b.val) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  inv := fun a => ⟨(a.val ^ (p - 2)) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩
  zero_ne_one := by
    intro h
    have hv := congrArg Fin.val h
    simp at hv
  add_assoc := fun a b c => by
    apply Fin.ext; dsimp only
    rw [Nat.mod_add_mod, Nat.add_mod_mod, Nat.add_assoc]
  add_comm := fun a b => by
    apply Fin.ext; dsimp only; rw [Nat.add_comm]
  zero_add := fun a => by
    apply Fin.ext; dsimp only; rw [Nat.zero_add, Nat.mod_eq_of_lt a.isLt]
  add_zero := fun a => by
    apply Fin.ext; dsimp only; rw [Nat.add_zero, Nat.mod_eq_of_lt a.isLt]
  add_neg := fun a => by
    apply Fin.ext; dsimp only
    rw [Nat.add_mod_mod, Nat.mod_eq_of_lt a.isLt]
    have hadd : a.val + (p - a.val) = p := by omega
    rw [hadd, Nat.mod_self]
  mul_assoc := fun a b c => by
    apply Fin.ext; dsimp only
    rw [Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.mul_assoc]
  mul_comm := fun a b => by
    apply Fin.ext; dsimp only; rw [Nat.mul_comm]
  one_mul := fun a => by
    apply Fin.ext; dsimp only; rw [Nat.one_mul, Nat.mod_eq_of_lt a.isLt]
  mul_one := fun a => by
    apply Fin.ext; dsimp only; rw [Nat.mul_one, Nat.mod_eq_of_lt a.isLt]
  mul_zero := fun a => by
    apply Fin.ext; dsimp only; rw [Nat.mul_zero, Nat.zero_mod]
  zero_mul := fun a => by
    apply Fin.ext; dsimp only; rw [Nat.zero_mul, Nat.zero_mod]
  left_distrib := fun a b c => by
    apply Fin.ext; dsimp only
    rw [Nat.mul_mod_mod, Nat.mul_add, Nat.add_mod]
  mul_inv := fun a ha => by
    apply Fin.ext; dsimp only
    have hp2 : 2 ≤ p := hp.1
    have haval_ne : a.val ≠ 0 := fun h0 => ha (Fin.ext h0)
    have hamod : a.val % p ≠ 0 := by rw [Nat.mod_eq_of_lt a.isLt]; exact haval_ne
    rw [Nat.mul_mod_mod]
    have hexp : a.val * a.val ^ (p - 2) = a.val ^ (p - 1) := by
      have h1 : p - 1 = (p - 2) + 1 := by omega
      rw [h1, Nat.pow_succ, Nat.mul_comm]
    rw [hexp]
    exact fermat_little_pow_mod_prime p hp a.val hamod

-- ============================================================================
-- Section 3: Mod-p Hamming Graph G_{n, p} on Fin n -> Bool & Walsh-Hadamard
-- ============================================================================

/-- Prepend a Bool bit to a Fin n → Bool vector. -/
def finCons {n : Nat} (b : Bool) (tail : Fin n → Bool) : Fin (n + 1) → Bool
  | ⟨0, _⟩ => b
  | ⟨k + 1, hk⟩ => tail ⟨k, Nat.lt_of_succ_lt_succ hk⟩

/-- Hamming weight of a binary vector x : Fin n → Bool. -/
def hamWeightVec : {n : Nat} → (Fin n → Bool) → Nat
  | 0, _ => 0
  | _ + 1, x => (if x ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) + hamWeightVec (fun i => x i.succ)

/-- Hamming distance between two binary vectors x, y : Fin n → Bool. -/
def hamDistVec : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | _ + 1, x, y =>
      (if x ⟨0, Nat.zero_lt_succ _⟩ != y ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
      hamDistVec (fun i => x i.succ) (fun i => y i.succ)

/-- Antipodal complement of a binary vector x : Fin n → Bool. -/
def bitComplVec {n : Nat} (x : Fin n → Bool) : Fin n → Bool :=
  fun i => !(x i)

/-- Binary dot product count ⟨u, x⟩ = |{i : u i = true ∧ x i = true}|. -/
def dotCountVec : {n : Nat} → (Fin n → Bool) → (Fin n → Bool) → Nat
  | 0, _, _ => 0
  | _ + 1, u, x =>
      (if u ⟨0, Nat.zero_lt_succ _⟩ && x ⟨0, Nat.zero_lt_succ _⟩ then 1 else 0) +
      dotCountVec (fun i => u i.succ) (fun i => x i.succ)

/-- Walsh-Hadamard character sign (-1)^{⟨u, x⟩} ∈ {-1, +1}. -/
def walshSign {n : Nat} (u x : Fin n → Bool) : Int :=
  if dotCountVec u x % 2 = 0 then 1 else -1

/-- Sum over the entire hypercube F_2^n = (Fin n → Bool). -/
def sumBoolVec : {n : Nat} → ((Fin n → Bool) → Int) → Int
  | 0, f => f (fun i => Fin.elim0 i)
  | _ + 1, f =>
      sumBoolVec (fun tail => f (finCons false tail)) +
      sumBoolVec (fun tail => f (finCons true tail))

/-- Walsh-Hadamard transform f_hat(u) = ∑_{x ∈ F_2^n} f(x) (-1)^{⟨u, x⟩}. -/
def walshTransform {n : Nat} (f : (Fin n → Bool) → Int) (u : Fin n → Bool) : Int :=
  sumBoolVec (fun x => f x * walshSign u x)

theorem hamDistVec_symm : ∀ {n : Nat} (x y : Fin n → Bool),
    hamDistVec x y = hamDistVec y x
  | 0, _, _ => rfl
  | _ + 1, x, y => by
      simp only [hamDistVec]
      rw [hamDistVec_symm (fun i => x i.succ) (fun i => y i.succ)]
      cases x ⟨0, Nat.zero_lt_succ _⟩ <;> cases y ⟨0, Nat.zero_lt_succ _⟩ <;> rfl

theorem hamDistVec_eq_zero_iff : ∀ {n : Nat} (x y : Fin n → Bool),
    hamDistVec x y = 0 ↔ x = y
  | 0, _, _ => ⟨fun _ => funext (fun i => Fin.elim0 i), fun _ => rfl⟩
  | n + 1, x, y => by
      constructor
      · intro h0
        simp only [hamDistVec] at h0
        have hhead : (if x ⟨0, Nat.zero_lt_succ n⟩ != y ⟨0, Nat.zero_lt_succ n⟩ then 1 else 0) = 0 := by omega
        have htail : hamDistVec (fun i => x i.succ) (fun i => y i.succ) = 0 := by omega
        have hxeq : x ⟨0, Nat.zero_lt_succ n⟩ = y ⟨0, Nat.zero_lt_succ n⟩ := by
          have hb : ∀ a b : Bool, (if a != b then (1 : Nat) else 0) = 0 → a = b := by
            intro a b; cases a <;> cases b <;> decide
          exact hb _ _ hhead
        have hteq : (fun i : Fin n => x i.succ) = (fun i : Fin n => y i.succ) :=
          (hamDistVec_eq_zero_iff (fun i : Fin n => x i.succ) (fun i : Fin n => y i.succ)).mp htail
        funext i
        cases i with
        | mk k hk =>
            cases k with
            | zero => exact hxeq
            | succ k' => exact congrFun hteq ⟨k', Nat.lt_of_succ_lt_succ hk⟩
      · intro heq
        subst heq
        simp only [hamDistVec, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        exact (hamDistVec_eq_zero_iff (fun i : Fin n => x i.succ) (fun i : Fin n => x i.succ)).mpr rfl

/-- Constructive DecidableEq instance for Fin n → Bool (zero Classical.choice). -/
instance instDecidableEqBoolVec {n : Nat} : DecidableEq (Fin n → Bool) := fun x y =>
  if h : hamDistVec x y = 0 then
    isTrue ((hamDistVec_eq_zero_iff x y).mp h)
  else
    isFalse (fun heq => h ((hamDistVec_eq_zero_iff x y).mpr heq))

/-- Explicit adjacency relation of the mod-p Hamming graph G_{n, p} on Fin n → Bool. -/
def modPHammingAdj (n p : Nat) (x y : Fin n → Bool) : Prop :=
  x ≠ y ∧ hamDistVec x y % p = 0

/-- The mod-p Hamming Cayley graph G_{n, p} on Fin n → Bool. -/
def modPHammingGraph (n p : Nat) : SimpleGraph (Fin n → Bool) where
  adj := modPHammingAdj n p
  irrefl := fun _ h => h.1 rfl
  symm := fun x y ⟨hne, hdiv⟩ => ⟨hne.symm, by rw [hamDistVec_symm]; exact hdiv⟩

/-- The Fermat fitting matrix M^{(n, p)}_{xy} = (1 - d_H(x, y)^{p-1}) mod p over ZMod p. -/
def fermatMatrix (n p : Nat) (hp : IsPrime p) (x y : Fin n → Bool) : Fin p :=
  ⟨(1 + p - ((hamDistVec x y) ^ (p - 1)) % p) % p, Nat.mod_lt _ (by have := hp.1; omega)⟩

/-- Even-weight lower-bound code E_{p-1} = {x ∈ F_2^n : |x| even ∧ |x| <= p - 1}. -/
def evenWeightCode (n p : Nat) (x : Fin n → Bool) : Prop :=
  hamWeightVec x % 2 = 0 ∧ hamWeightVec x ≤ p - 1

/-- True-twin map (u, b) ↦ (if b then bitComplVec u else u) prepended with bit b. -/
def twinMap {n : Nat} (p : (Fin n → Bool) × Bool) : Fin (n + 1) → Bool :=
  finCons p.2 (if p.2 then bitComplVec p.1 else p.1)

/-- Inverse of twinMap. -/
def twinInv {n : Nat} (x : Fin (n + 1) → Bool) : (Fin n → Bool) × Bool :=
  let b := x ⟨0, Nat.zero_lt_succ n⟩
  let tail : Fin n → Bool := fun i => x i.succ
  (if b then bitComplVec tail else tail, b)

-- ============================================================================
-- Section 4: Explicit Walsh-Hadamard Orthogonality & Antipodal Vanishing
-- ============================================================================

-- ============================================================================
-- Section 5: Exact Z[omega] Arithmetic and All-n >= 49 Lovasz-Theta Separation
-- ============================================================================

/-- Eisenstein integer multiplication in Z[omega] (omega^2 + omega + 1 = 0). -/
def zwMul (u v : Int × Int) : Int × Int :=
  (u.1 * v.1 - u.2 * v.2, u.1 * v.2 + u.2 * v.1 - u.2 * v.2)

/-- Exponentiation in Z[omega]. -/
def zwPow (base : Int × Int) : Nat → Int × Int
  | 0 => (1, 0)
  | k + 1 => zwMul (zwPow base k) base

/-- Algebraic trace Tr_{Q(omega)/Q}(a + b omega) = 2a - b. -/
def zwTrace (z : Int × Int) : Int :=
  2 * z.1 - z.2

/-- Algebraic norm N(a + b omega) = a^2 - ab + b^2. -/
def zwNorm (z : Int × Int) : Int :=
  z.1 * z.1 - z.1 * z.2 + z.2 * z.2

/-- Exact complement degree bar_d(comp(G_{n, 3})) = (2 * 2^n - Tr((1 + omega)^n)) / 3. -/
def barDegP3 (n : Nat) : Int :=
  (2 * ((2 ^ n : Nat) : Int) - zwTrace (zwPow (1, 1) n)) / 3

/-- Exact complement eigenvalue bar_lambda_k(comp(G_{n, 3})) = -Tr((1+w)^{n-k}(1-w)^k) / 3. -/
def barLambdaP3 (n k : Nat) : Int :=
  -(zwTrace (zwMul (zwPow (1, 1) (n - k)) (zwPow (1, -1) k))) / 3

def intMin (a b : Int) : Int :=
  if a ≤ b then a else b

/-- Minimum complement eigenvalue bar_lambda_min(comp(G_{n, 3})) over 1 <= k <= n. -/
def barLambdaMinAux (n : Nat) : Nat → Int
  | 0 => 0
  | 1 => barLambdaP3 n 1
  | k + 1 => intMin (barLambdaMinAux n k) (barLambdaP3 n (k + 1))

def barLambdaMinP3 (n : Nat) : Int :=
  barLambdaMinAux n n

/-- Exact F_3-Haemers rank formula of M^{(n, 3)}. -/
def rankP3 (n : Nat) : Nat :=
  if n % 3 = 0 then 1 + n * (n - 1) / 2 else 1 + n + n * (n - 1) / 2

end ModPHammingCapacity


