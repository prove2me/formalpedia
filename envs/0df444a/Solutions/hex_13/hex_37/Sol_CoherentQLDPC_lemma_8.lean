-- Prove2me | solution 1 for CoherentQLDPC.lemma_8
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:09:53.838751+00:00
-- url     : https://prove2.me/submissions/5530dabf-3670-45e7-bf7a-46238824c7ab

import Mathlib
import Definitions.hex_fb.hex_fe.Def_CoherentQLDPC_Code

open Matrix

open CoherentQLDPC

set_option linter.unusedSectionVars false

namespace CQAux39

/-- The phase in `σ_a σ_b = ph a b • σ_{a ⊕ b}`. -/
def ph (a b : Fin 4) : ℂ :=
  (![![1, 1, 1, 1], ![1, 1, Complex.I, -Complex.I], ![1, -Complex.I, 1, Complex.I],
    ![1, Complex.I, -Complex.I, 1]] : Fin 4 → Fin 4 → ℂ) a b

/-- The Klein-group product of Pauli labels (bitwise xor of the 2-bit codes). -/
def pxor (a b : Fin 4) : Fin 4 :=
  (![![0, 1, 2, 3], ![1, 0, 3, 2], ![2, 3, 0, 1], ![3, 2, 1, 0]] : Fin 4 → Fin 4 → Fin 4) a b

/-- The commutation sign of two Pauli labels. -/
def eps (a b : Fin 4) : ℂ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

lemma sigma_mul (a b : Fin 4) : sigma a * sigma b = ph a b • sigma (pxor a b) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigma, ph, pxor, Matrix.mul_apply, Fin.sum_univ_two]

lemma sigma_comm (a b : Fin 4) : sigma a * sigma b = eps a b • (sigma b * sigma a) := by
  fin_cases a <;> fin_cases b <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigma, eps, Matrix.mul_apply, Fin.sum_univ_two]

lemma eps_sq (a b : Fin 4) : eps a b * eps a b = 1 := by
  unfold eps; split_ifs <;> norm_num

lemma eps_zero_left (b : Fin 4) : eps 0 b = 1 := by simp [eps]
lemma eps_zero_right (a : Fin 4) : eps a 0 = 1 := by simp [eps]
lemma ph_zero_right (a : Fin 4) : ph a 0 = 1 := by fin_cases a <;> rfl
lemma ph_zero_left (b : Fin 4) : ph 0 b = 1 := by fin_cases b <;> rfl
lemma pxor_zero_right (a : Fin 4) : pxor a 0 = a := by fin_cases a <;> rfl
lemma pxor_zero_left (b : Fin 4) : pxor 0 b = b := by fin_cases b <;> rfl

lemma sigma_conjTranspose (a : Fin 4) : (sigma a)ᴴ = sigma a := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;> simp [sigma]

lemma sigma_zero : sigma 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [sigma]

/-- Product of operators given qubit-wise. -/
def tens {n : ℕ} (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) : QOp n :=
  Matrix.of fun x y => ∏ i, M i (x i) (y i)

lemma pauliOp_eq_tens {n : ℕ} (p : PauliWord n) : pauliOp p = tens (fun i => sigma (p i)) := rfl

lemma tens_mul {n : ℕ} (M N : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens M * tens N = tens (fun i => M i * N i) := by
  ext x y
  simp only [tens, Matrix.mul_apply, Matrix.of_apply]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tens_smul {n : ℕ} (c : Fin n → ℂ) (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens (fun i => c i • M i) = (∏ i, c i) • tens M := by
  ext x y
  simp only [tens, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma tens_one {n : ℕ} : tens (fun _ : Fin n => (1 : Matrix (Fin 2) (Fin 2) ℂ)) = 1 := by
  ext x y
  simp only [tens, Matrix.of_apply, Matrix.one_apply]
  by_cases h : x = y
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

lemma pauliOp_mul {n : ℕ} (p q : PauliWord n) :
    pauliOp p * pauliOp q = (∏ i, ph (p i) (q i)) • pauliOp (fun i => pxor (p i) (q i)) := by
  rw [pauliOp_eq_tens, pauliOp_eq_tens, tens_mul, pauliOp_eq_tens, ← tens_smul]
  congr 1
  funext i
  exact sigma_mul _ _

/-- The commutation sign of two Pauli words. -/
def sgn {n : ℕ} (p q : PauliWord n) : ℂ := ∏ i, eps (p i) (q i)

lemma pauliOp_comm {n : ℕ} (p q : PauliWord n) :
    pauliOp p * pauliOp q = sgn p q • (pauliOp q * pauliOp p) := by
  rw [pauliOp_eq_tens, pauliOp_eq_tens, tens_mul, tens_mul, sgn, ← tens_smul]
  congr 1
  funext i
  exact sigma_comm _ _

lemma sgn_sq {n : ℕ} (p q : PauliWord n) : sgn p q * sgn p q = 1 := by
  unfold sgn
  rw [← Finset.prod_mul_distrib]
  exact Finset.prod_eq_one fun i _ => eps_sq _ _

lemma pauliOp_conjTranspose {n : ℕ} (p : PauliWord n) : (pauliOp p)ᴴ = pauliOp p := by
  ext x y
  simp only [pauliOp, Matrix.conjTranspose_apply, Matrix.of_apply, star_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [← Matrix.conjTranspose_apply, sigma_conjTranspose]

lemma sigma_sq (a : Fin 4) : sigma a * sigma a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [sigma, Matrix.mul_apply, Fin.sum_univ_two]

lemma pauliOp_sq {n : ℕ} (p : PauliWord n) : pauliOp p * pauliOp p = 1 := by
  rw [pauliOp_eq_tens, tens_mul, ← tens_one]
  congr 1
  funext i
  exact sigma_sq _

section syndrome

variable {n : ℕ} (C : StabilizerCode n)

/-- The sign `±1` of a generator. -/
def gsign (j : Fin C.m) : ℂ := if C.sign j then -1 else 1

lemma gen_eq (j : Fin C.m) : C.gen j = gsign C j • pauliOp (C.word j) := rfl

lemma gsign_sq (j : Fin C.m) : gsign C j * gsign C j = 1 := by
  unfold gsign; split_ifs <;> norm_num

lemma gen_sq (j : Fin C.m) : C.gen j * C.gen j = 1 := by
  rw [gen_eq, Matrix.smul_mul, Matrix.mul_smul, smul_smul, pauliOp_sq, gsign_sq, one_smul]

lemma pauli_gen_comm (p : PauliWord n) (j : Fin C.m) :
    pauliOp p * C.gen j = sgn p (C.word j) • (C.gen j * pauliOp p) := by
  rw [gen_eq, Matrix.mul_smul, Matrix.smul_mul, pauliOp_comm, smul_comm]

lemma sgn_eq_one_or (p q : PauliWord n) : sgn p q = 1 ∨ sgn p q = -1 := by
  have h := sgn_sq p q
  have : (sgn p q - 1) * (sgn p q + 1) = 0 := by ring_nf; rw [sq, h]; ring
  rcases mul_eq_zero.mp this with h1 | h1
  · left; linear_combination h1
  · right; linear_combination h1

lemma qop_one_ne_zero : (1 : QOp n) ≠ 0 := by
  intro h
  have := congrFun (congrFun h (fun _ => 0)) (fun _ => 0)
  simp at this

lemma syndromeOf_eq (p : PauliWord n) (j : Fin C.m) :
    C.syndromeOf p j = decide (sgn p (C.word j) = -1) := by
  unfold StabilizerCode.syndromeOf
  rcases sgn_eq_one_or p (C.word j) with h | h
  · have hc := pauli_gen_comm C p j
    rw [h, one_smul] at hc
    rw [decide_eq_decide]
    constructor
    · intro hanti
      exfalso
      rw [hc] at hanti
      -- `g P = -(g P)` forces `g P = 0`, impossible since `(g P)(P g) = 1`
      have h2 : C.gen j * pauliOp p = 0 := by
        have : (2 : ℂ) • (C.gen j * pauliOp p) = 0 := by
          rw [two_smul]; nth_rewrite 1 [hanti]; abel
        exact (smul_eq_zero.mp this).resolve_left (by norm_num)
      have h3 : C.gen j * pauliOp p * (pauliOp p * C.gen j) = 1 := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc (pauliOp p), pauliOp_sq, Matrix.one_mul, gen_sq]
      rw [h2, Matrix.zero_mul] at h3
      exact qop_one_ne_zero (h3.symm)
    · intro h'
      rw [h] at h'
      norm_num at h'
  · have hc := pauli_gen_comm C p j
    rw [h, neg_one_smul] at hc
    simp [hc, h]

/-- `±1` according to a bit. -/
def bsign (b : Bool) : ℂ := if b then -1 else 1

lemma sgn_eq_bsign (p : PauliWord n) (j : Fin C.m) :
    sgn p (C.word j) = bsign (C.syndromeOf p j) := by
  rw [syndromeOf_eq, bsign]
  rcases sgn_eq_one_or p (C.word j) with h | h <;> simp [h]

/-- Pushing a matrix through a product of factors. -/
lemma push_list {X : QOp n} : ∀ (k : ℕ) (f g : Fin k → QOp n), (∀ i, X * f i = g i * X) →
    X * (List.ofFn f).prod = (List.ofFn g).prod * X
  | 0, f, g, _ => by simp
  | k + 1, f, g, h => by
    rw [List.ofFn_succ, List.ofFn_succ, List.prod_cons, List.prod_cons, ← Matrix.mul_assoc, h 0,
      Matrix.mul_assoc, push_list k _ _ (fun i => h i.succ), Matrix.mul_assoc]

lemma pauli_synProj (p : PauliWord n) (s : Fin C.m → Bool) :
    pauliOp p * C.synProj s =
      C.synProj (fun j => xor (s j) (C.syndromeOf p j)) * pauliOp p := by
  unfold StabilizerCode.synProj
  apply push_list
  intro j
  rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_add, Matrix.add_mul, Matrix.mul_one,
    Matrix.one_mul, Matrix.mul_smul, Matrix.smul_mul, pauli_gen_comm, smul_smul, sgn_eq_bsign]
  have key : ∀ b1 b2 : Bool, (if b1 = true then (-1 : ℂ) else 1) * bsign b2 =
      (if (xor b1 b2) = true then (-1 : ℂ) else 1) := by
    intro b1 b2; cases b1 <;> cases b2 <;> simp [bsign]
  rw [key]

/-- The `j`-th factor `½(1 + (−1)^{t_j} g_j)` of `Π_t`. -/
noncomputable def fac (t : Fin C.m → Bool) (j : Fin C.m) : QOp n :=
  (1 / 2 : ℂ) • (1 + (if t j then (-1 : ℂ) else 1) • C.gen j)

lemma synProj_eq (t : Fin C.m → Bool) : C.synProj t = (List.ofFn (fac C t)).prod := rfl

section comm

variable (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i)
include hcomm

lemma gen_comm_fac (t : Fin C.m → Bool) (i j : Fin C.m) : Commute (C.gen i) (fac C t j) := by
  unfold fac
  refine Commute.smul_right ?_ _
  refine Commute.add_right (Commute.one_right _) ?_
  exact Commute.smul_right (hcomm i j) _

lemma fac_comm (t t' : Fin C.m → Bool) (i j : Fin C.m) : Commute (fac C t i) (fac C t' j) := by
  unfold fac
  refine Commute.smul_left ?_ _
  refine Commute.add_left (Commute.one_left _) ?_
  refine Commute.smul_left ?_ _
  exact gen_comm_fac C hcomm t' i j

lemma gen_comm_synProj (t : Fin C.m → Bool) (j : Fin C.m) : Commute (C.gen j) (C.synProj t) := by
  rw [synProj_eq]
  apply Commute.list_prod_right
  intro b hb
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hb
  exact gen_comm_fac C hcomm t j i

lemma gen_mul_synProj (t : Fin C.m → Bool) (j : Fin C.m) :
    C.gen j * C.synProj t = bsign (t j) • C.synProj t := by
  rw [synProj_eq]
  have hmem : fac C t j ∈ List.ofFn (fac C t) := List.mem_ofFn.mpr ⟨j, rfl⟩
  have hperm := List.perm_cons_erase hmem
  have hpw : (List.ofFn (fac C t)).Pairwise Commute := by
    rw [List.pairwise_ofFn]
    intro i k _
    exact fac_comm C hcomm t t i k
  rw [hperm.prod_eq' hpw, List.prod_cons, ← Matrix.mul_assoc, ← Matrix.smul_mul]
  congr 1
  unfold fac bsign
  rw [Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one, Matrix.mul_smul, gen_sq]
  split_ifs <;> module

lemma synProj_mul_codeProj (t : Fin C.m → Bool) (ht : t ≠ fun _ => false) :
    C.synProj t * C.codeProj = 0 := by
  obtain ⟨j, hj⟩ : ∃ j, t j = true := by
    by_contra h
    push_neg at h
    exact ht (funext fun j => by simpa using h j)
  have h1 : C.gen j * (C.synProj t * C.codeProj) = -(C.synProj t * C.codeProj) := by
    rw [← Matrix.mul_assoc, gen_mul_synProj C hcomm, hj, Matrix.smul_mul, bsign, if_pos rfl,
      neg_one_smul]
  have h2 : C.gen j * (C.synProj t * C.codeProj) = C.synProj t * C.codeProj := by
    rw [← Matrix.mul_assoc, (gen_comm_synProj C hcomm t j).eq, Matrix.mul_assoc]
    unfold StabilizerCode.codeProj
    rw [gen_mul_synProj C hcomm, bsign, if_neg (by simp), one_smul]
  rw [h2] at h1
  have : (2 : ℂ) • (C.synProj t * C.codeProj) = 0 := by
    rw [two_smul]; nth_rewrite 2 [h1]; abel
  exact (smul_eq_zero.mp this).resolve_left (by norm_num)

lemma codeProj_mul_gen (j : Fin C.m) : C.codeProj * C.gen j = C.codeProj := by
  unfold StabilizerCode.codeProj
  rw [← (gen_comm_synProj C hcomm _ j).eq]
  rw [gen_mul_synProj C hcomm, bsign, if_neg (by simp), one_smul]

lemma codeProj_idem : C.codeProj * C.codeProj = C.codeProj := by
  have hfac : ∀ j, C.codeProj * fac C (fun _ => false) j = C.codeProj := by
    intro j
    unfold fac
    rw [if_neg (by simp), one_smul, Matrix.mul_smul, Matrix.mul_add, Matrix.mul_one,
      codeProj_mul_gen C hcomm]
    module
  have key : ∀ (k : ℕ) (f : Fin k → QOp n), (∀ i, C.codeProj * f i = C.codeProj) →
      C.codeProj * (List.ofFn f).prod = C.codeProj := by
    intro k
    induction k with
    | zero => intro f _; simp
    | succ k ih =>
      intro f hf
      rw [List.ofFn_succ, List.prod_cons, ← Matrix.mul_assoc, hf 0]
      exact ih _ (fun i => hf i.succ)
  conv_lhs => rw [StabilizerCode.codeProj, synProj_eq]
  exact key _ _ hfac

lemma synProj_mul_codeProj' (t : Fin C.m → Bool) :
    C.synProj t * C.codeProj = if t = (fun _ => false) then C.codeProj else 0 := by
  split_ifs with ht
  · rw [ht]; exact codeProj_idem C hcomm
  · exact synProj_mul_codeProj C hcomm t ht

end comm

end syndrome

/-! ### Components of the check graph -/

section components

variable {n : ℕ} (G : SimpleGraph (Fin n)) (R : Finset (Fin n))

/-- The component of `i` in `G[R]`. -/
noncomputable def compOf (i : Fin n) (hi : i ∈ R) : Finset (Fin n) := by
  classical
  exact R.filter fun j => ∃ hj : j ∈ R,
    (G.induce (R : Set (Fin n))).Reachable ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩

variable {G R}

lemma mem_compOf {i : Fin n} {hi : i ∈ R} {j : Fin n} :
    j ∈ compOf G R i hi ↔ ∃ hj : j ∈ R,
      (G.induce (R : Set (Fin n))).Reachable ⟨i, by simpa using hi⟩ ⟨j, by simpa using hj⟩ := by
  classical
  unfold compOf
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨_, h⟩; exact h
  · rintro ⟨hj, h⟩; exact ⟨hj, hj, h⟩

lemma self_mem_compOf {i : Fin n} (hi : i ∈ R) : i ∈ compOf G R i hi :=
  mem_compOf.mpr ⟨hi, SimpleGraph.Reachable.refl _⟩

lemma compOf_subset {i : Fin n} (hi : i ∈ R) : compOf G R i hi ⊆ R := by
  intro j hj
  exact (mem_compOf.mp hj).1

lemma compOf_sep {i : Fin n} (hi : i ∈ R) {x y : Fin n} (hx : x ∈ compOf G R i hi) (hy : y ∈ R)
    (hyK : y ∉ compOf G R i hi) : ¬ G.Adj x y := by
  intro hadj
  apply hyK
  obtain ⟨hxR, hreach⟩ := mem_compOf.mp hx
  refine mem_compOf.mpr ⟨hy, hreach.trans ?_⟩
  apply SimpleGraph.Adj.reachable
  rw [SimpleGraph.induce_adj]
  exact hadj

lemma compOf_connected {i : Fin n} (hi : i ∈ R) :
    IsConnectedSet G (compOf G R i hi) := by
  classical
  set K := compOf G R i hi with hK
  have hiK : i ∈ K := self_mem_compOf hi
  -- every vertex of `K` is reachable from `i` inside `G[K]`
  have key : ∀ w : (R : Set (Fin n)),
      Relation.ReflTransGen (G.induce (R : Set (Fin n))).Adj ⟨i, by simpa using hi⟩ w →
        ∃ hw : w.1 ∈ K, (G.induce (K : Set (Fin n))).Reachable ⟨i, by simpa using hiK⟩
          ⟨w.1, by simpa using hw⟩ := by
    intro w hw
    induction hw with
    | refl => exact ⟨hiK, SimpleGraph.Reachable.refl _⟩
    | tail hab hbc ih =>
      rename_i b c
      obtain ⟨hbK, hreach⟩ := ih
      have hcK : c.1 ∈ K := by
        refine mem_compOf.mpr ⟨by simpa using c.2, ?_⟩
        exact (SimpleGraph.reachable_iff_reflTransGen _ _).mpr (hab.tail hbc)
      refine ⟨hcK, hreach.trans (SimpleGraph.Adj.reachable ?_)⟩
      rw [SimpleGraph.induce_adj]
      rw [SimpleGraph.induce_adj] at hbc
      exact hbc
  unfold IsConnectedSet
  rw [SimpleGraph.connected_iff]
  refine ⟨?_, ⟨⟨i, by simpa using hiK⟩⟩⟩
  intro u v
  have hu : ∀ u : (K : Set (Fin n)), (G.induce (K : Set (Fin n))).Reachable
      ⟨i, by simpa using hiK⟩ u := by
    intro u
    obtain ⟨huR, hreach⟩ := mem_compOf.mp (show u.1 ∈ K by simpa using u.2)
    obtain ⟨_, h⟩ := key ⟨u.1, by simpa using huR⟩
      ((SimpleGraph.reachable_iff_reflTransGen _ _).mp hreach)
    exact h
  exact (hu u).symm.trans (hu v)

lemma compOf_isComponent {i : Fin n} (hi : i ∈ R) : IsComponentOf G R (compOf G R i hi) :=
  ⟨compOf_subset hi, compOf_connected hi, fun x hx y hy hyK => compOf_sep hi hx hy hyK⟩

end components

/-! ### Splitting a Pauli word along a set of qubits -/

section split

variable {n : ℕ}

/-- The part of `E` on `K`. -/
def onSet (E : PauliWord n) (K : Finset (Fin n)) : PauliWord n := fun q => if q ∈ K then E q else 0

/-- The part of `E` off `K`. -/
def offSet (E : PauliWord n) (K : Finset (Fin n)) : PauliWord n := fun q => if q ∈ K then 0 else E q

lemma pauliOp_split (E : PauliWord n) (K : Finset (Fin n)) :
    pauliOp E = pauliOp (onSet E K) * pauliOp (offSet E K) := by
  rw [pauliOp_mul]
  have h1 : ∀ i, ph (onSet E K i) (offSet E K i) = 1 := by
    intro i; unfold onSet offSet
    split_ifs
    · exact ph_zero_right _
    · exact ph_zero_left _
  have h2 : (fun i => pxor (onSet E K i) (offSet E K i)) = E := by
    funext i; unfold onSet offSet
    split_ifs
    · exact pxor_zero_right _
    · exact pxor_zero_left _
  simp only [h1, Finset.prod_const_one, one_smul, h2]

lemma sgn_split (E w : PauliWord n) (K : Finset (Fin n)) :
    sgn E w = sgn (onSet E K) w * sgn (offSet E K) w := by
  unfold sgn
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  unfold onSet offSet
  split_ifs
  · rw [eps_zero_left, mul_one]
  · rw [eps_zero_left, one_mul]

lemma pauliOp_zero_word : pauliOp (fun _ : Fin n => (0 : Fin 4)) = 1 := by
  rw [pauliOp_eq_tens, ← tens_one]
  congr 1; funext i; exact sigma_zero

lemma mem_pauliSupp (p : PauliWord n) (q : Fin n) : q ∈ pauliSupp p ↔ p q ≠ 0 := by
  unfold pauliSupp
  rw [Finset.mem_filter]
  simp

lemma pauliSupp_onSet (E : PauliWord n) (K : Finset (Fin n)) : pauliSupp (onSet E K) ⊆ K := by
  intro q hq
  rw [mem_pauliSupp] at hq
  by_contra h
  exact hq (by simp [onSet, h])

lemma pauliSupp_offSet (E : PauliWord n) (K : Finset (Fin n)) :
    pauliSupp (offSet E K) ⊆ pauliSupp E \ K := by
  intro q hq
  rw [mem_pauliSupp] at hq
  rw [Finset.mem_sdiff, mem_pauliSupp]
  by_cases h : q ∈ K
  · exact absurd (by simp [offSet, h]) hq
  · refine ⟨?_, h⟩
    simpa [offSet, h] using hq

end split

/-! ### Pauli words with trivial syndrome supported on sub-distance clusters -/

section scalar

variable {n : ℕ} (C : StabilizerCode n)

lemma syndrome_zero_iff (p : PauliWord n) :
    C.syndromeOf p = (fun _ => false) ↔ ∀ j, sgn p (C.word j) = 1 := by
  constructor
  · intro h j
    have := sgn_eq_bsign C p j
    rw [h] at this
    simpa [bsign] using this
  · intro h
    funext j
    rw [syndromeOf_eq, h j]
    simp only [decide_eq_false_iff_not]
    norm_num

lemma codeProj_comm_of_syn (q : PauliWord n) (hq : C.syndromeOf q = fun _ => false) :
    C.codeProj * pauliOp q = pauliOp q * C.codeProj := by
  have h := pauli_synProj C q (fun _ => false)
  have hx : (fun j => xor false (C.syndromeOf q j)) = fun _ => false := by
    funext j; rw [hq]; rfl
  rw [hx] at h
  exact h.symm

lemma codeProj_pauli_codeProj (hcomm : ∀ i j, C.gen i * C.gen j = C.gen j * C.gen i)
    (q : PauliWord n) :
    C.codeProj * pauliOp q * C.codeProj =
      if C.syndromeOf q = (fun _ => false) then pauliOp q * C.codeProj else 0 := by
  have h := pauli_synProj C q (C.syndromeOf q)
  have hx : (fun j => xor (C.syndromeOf q j) (C.syndromeOf q j)) = fun _ => false := by
    funext j; simp
  rw [hx] at h
  have e : C.codeProj * pauliOp q = pauliOp q * C.synProj (C.syndromeOf q) := by
    unfold StabilizerCode.codeProj; rw [h]
  rw [e, Matrix.mul_assoc, synProj_mul_codeProj' C hcomm]
  split_ifs <;> simp

lemma scalar_aux (hC : C.IsValid) {d : ℕ} (hd : C.DistanceAtLeast d) {R : Finset (Fin n)}
    (hR : AllComponentsSmall C.checkGraph R d) :
    ∀ (N : ℕ) (E : PauliWord n), (pauliSupp E).card ≤ N → pauliSupp E ⊆ R →
      C.syndromeOf E = (fun _ => false) →
      ∃ μ : ℂ, C.codeProj * pauliOp E * C.codeProj = μ • C.codeProj := by
  obtain ⟨hcomm, hVV, hVV'⟩ := hC
  have hzero : ∀ E : PauliWord n, pauliSupp E = ∅ →
      ∃ μ : ℂ, C.codeProj * pauliOp E * C.codeProj = μ • C.codeProj := by
    intro E hempty
    have hE : E = fun _ => 0 := by
      funext q
      by_contra h
      have : q ∈ pauliSupp E := (mem_pauliSupp E q).mpr h
      rw [hempty] at this
      simp at this
    refine ⟨1, ?_⟩
    rw [hE, pauliOp_zero_word, Matrix.mul_one, codeProj_idem C hcomm, one_smul]
  intro N
  induction N with
  | zero =>
    intro E hcard _ _
    exact hzero E (Finset.card_eq_zero.mp (Nat.le_zero.mp hcard))
  | succ N ih =>
    intro E hcard hER hsyn
    by_cases hempty : pauliSupp E = ∅
    · exact hzero E hempty
    obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.mpr hempty
    have hiR : i ∈ R := hER hi
    set K := compOf C.checkGraph R i hiR with hK
    have hKcard : K.card < d := hR K (compOf_isComponent hiR)
    -- a generator does not meet both `K` and `R \ K`
    have hstr : ∀ j, (∀ q ∈ K, C.word j q = 0) ∨ (∀ q ∈ R, q ∉ K → C.word j q = 0) := by
      intro j
      by_contra hcon
      push_neg at hcon
      obtain ⟨⟨x, hxK, hx⟩, ⟨y, hyR, hyK, hy⟩⟩ := hcon
      apply compOf_sep hiR hxK hyR hyK
      rw [StabilizerCode.checkGraph, SimpleGraph.fromRel_adj]
      refine ⟨fun hxy => hyK (hxy ▸ hxK), Or.inl ⟨j, (mem_pauliSupp _ _).mpr hx,
        (mem_pauliSupp _ _).mpr hy⟩⟩
    have hsgnE : ∀ j, sgn E (C.word j) = 1 := (syndrome_zero_iff C E).mp hsyn
    have hsynK : C.syndromeOf (onSet E K) = fun _ => false := by
      rw [syndrome_zero_iff]
      intro j
      rcases hstr j with h | h
      · unfold sgn
        refine Finset.prod_eq_one fun q _ => ?_
        unfold onSet
        split_ifs with hq
        · rw [h q hq, eps_zero_right]
        · exact eps_zero_left _
      · have h1 : sgn (offSet E K) (C.word j) = 1 := by
          unfold sgn
          refine Finset.prod_eq_one fun q _ => ?_
          unfold offSet
          split_ifs with hq
          · exact eps_zero_left _
          · by_cases hqR : q ∈ R
            · rw [h q hqR hq, eps_zero_right]
            · have : E q = 0 := by
                by_contra hE0
                exact hqR (hER ((mem_pauliSupp E q).mpr hE0))
              rw [this, eps_zero_left]
        have := sgn_split E (C.word j) K
        rw [hsgnE j, h1, mul_one] at this
        exact this.symm
    have hsynOff : C.syndromeOf (offSet E K) = fun _ => false := by
      rw [syndrome_zero_iff]
      intro j
      have h1 := (syndrome_zero_iff C _).mp hsynK j
      have := sgn_split E (C.word j) K
      rw [hsgnE j, h1, one_mul] at this
      exact this.symm
    -- the piece on `K` acts on the code space as a scalar
    obtain ⟨c, hc⟩ := hd (onSet E K)
      (lt_of_le_of_lt (Finset.card_le_card (pauliSupp_onSet E K)) hKcard) hsynK
    have hcK : C.codeProj * pauliOp (onSet E K) * C.codeProj = c • C.codeProj := by
      rw [← hVV']
      calc C.V * C.Vᴴ * pauliOp (onSet E K) * (C.V * C.Vᴴ)
          = C.V * (C.Vᴴ * pauliOp (onSet E K) * C.V) * C.Vᴴ := by simp only [Matrix.mul_assoc]
        _ = c • (C.V * C.Vᴴ) := by
            rw [hc, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul]
    -- the rest, by induction
    have hcardOff : (pauliSupp (offSet E K)).card ≤ N := by
      have hsub : pauliSupp (offSet E K) ⊂ pauliSupp E := by
        refine Finset.ssubset_iff_subset_ne.mpr
          ⟨fun q hq => (Finset.mem_sdiff.mp (pauliSupp_offSet E K hq)).1, ?_⟩
        intro heq
        have : i ∈ pauliSupp (offSet E K) := heq ▸ hi
        exact (Finset.mem_sdiff.mp (pauliSupp_offSet E K this)).2 (self_mem_compOf hiR)
      have := Finset.card_lt_card hsub
      omega
    obtain ⟨μ', hμ'⟩ := ih (offSet E K) hcardOff
      (fun q hq => hER (Finset.mem_sdiff.mp (pauliSupp_offSet E K hq)).1) hsynOff
    have hcommK := codeProj_comm_of_syn C (onSet E K) hsynK
    refine ⟨c * μ', ?_⟩
    rw [pauliOp_split E K]
    calc C.codeProj * (pauliOp (onSet E K) * pauliOp (offSet E K)) * C.codeProj
        = pauliOp (onSet E K) * (C.codeProj * pauliOp (offSet E K) * C.codeProj) := by
          rw [← Matrix.mul_assoc, hcommK]; simp only [Matrix.mul_assoc]
      _ = μ' • (pauliOp (onSet E K) * C.codeProj) := by rw [hμ', Matrix.mul_smul]
      _ = μ' • (C.codeProj * pauliOp (onSet E K) * C.codeProj) := by
          rw [hcommK, Matrix.mul_assoc, codeProj_idem C hcomm]
      _ = (c * μ') • C.codeProj := by rw [hcK, smul_smul, mul_comm]

end scalar

/-! ### Operators supported on `R` are spanned by Pauli words supported on `R` -/

section span

variable {n : ℕ}

/-- Pauli coefficients of a `2 × 2` matrix. -/
noncomputable def coefQ (M : Matrix (Fin 2) (Fin 2) ℂ) : Fin 4 → ℂ :=
  ![(M 0 0 + M 1 1) / 2, (M 0 1 + M 1 0) / 2, Complex.I * (M 0 1 - M 1 0) / 2,
    (M 0 0 - M 1 1) / 2]

lemma sigma_expand (M : Matrix (Fin 2) (Fin 2) ℂ) : M = ∑ a : Fin 4, coefQ M a • sigma a := by
  ext i j
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Fin.sum_univ_four]
  fin_cases i <;> fin_cases j <;> simp [sigma, coefQ] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

lemma coefQ_one (a : Fin 4) : coefQ 1 a = if a = 0 then 1 else 0 := by
  fin_cases a <;> simp [coefQ]

lemma tens_expand (M : Fin n → Matrix (Fin 2) (Fin 2) ℂ) :
    tens M = ∑ p : PauliWord n, (∏ i, coefQ (M i) (p i)) • pauliOp p := by
  ext x y
  have h : ∀ i, M i (x i) (y i) = ∑ a : Fin 4, coefQ (M i) a * sigma a (x i) (y i) := by
    intro i
    conv_lhs => rw [sigma_expand (M i)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [tens, Matrix.of_apply, h, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    pauliOp]
  rw [Fintype.prod_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  rw [Finset.prod_mul_distrib]

/-- The Pauli operators supported on `R`. -/
def pauliSet (R : Finset (Fin n)) : Set (QOp n) :=
  {M | ∃ p : PauliWord n, pauliSupp p ⊆ R ∧ M = pauliOp p}

/-- The qubit-wise factors of a matrix unit on `R`. -/
noncomputable def unitFac (R : Finset (Fin n)) (u v : ↥R → Fin 2) (i : Fin n) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  if h : i ∈ R then Matrix.single (u ⟨i, h⟩) (v ⟨i, h⟩) 1 else 1

lemma tens_unitFac_mem (R : Finset (Fin n)) (u v : ↥R → Fin 2) :
    tens (unitFac R u v) ∈ Submodule.span ℂ (pauliSet R) := by
  rw [tens_expand]
  refine Submodule.sum_mem _ fun p _ => ?_
  by_cases hp : pauliSupp p ⊆ R
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨p, hp, rfl⟩)
  · obtain ⟨i, hi, hiR⟩ := Finset.not_subset.mp hp
    have h0 : ∏ i, coefQ (unitFac R u v i) (p i) = 0 := by
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      rw [unitFac, dif_neg hiR, coefQ_one, if_neg ((mem_pauliSupp p i).mp hi)]
    rw [h0, zero_smul]
    exact Submodule.zero_mem _

lemma prod_unitFac (R : Finset (Fin n)) (u v : ↥R → Fin 2) (x y : Qb n) :
    ∏ i, unitFac R u v i (x i) (y i) =
      if u = restr R x ∧ v = restr R y ∧ (∀ i, i ∉ R → x i = y i) then 1 else 0 := by
  split_ifs with h
  · obtain ⟨hu, hv, hxy⟩ := h
    refine Finset.prod_eq_one fun i _ => ?_
    unfold unitFac
    split_ifs with hi
    · have h1 : u ⟨i, hi⟩ = x i := by rw [hu]; rfl
      have h2 : v ⟨i, hi⟩ = y i := by rw [hv]; rfl
      simp [Matrix.single_apply, h1, h2]
    · simp [Matrix.one_apply, hxy i hi]
  · simp only [not_and_or] at h
    rcases h with hu | hv | hxy
    · obtain ⟨⟨i, hi⟩, hne⟩ := Function.ne_iff.mp hu
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [unitFac, dif_pos hi, Matrix.single_apply]
      rw [if_neg]
      rintro ⟨h1, -⟩
      exact hne h1
    · obtain ⟨⟨i, hi⟩, hne⟩ := Function.ne_iff.mp hv
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [unitFac, dif_pos hi, Matrix.single_apply]
      rw [if_neg]
      rintro ⟨-, h2⟩
      exact hne h2
    · push_neg at hxy
      obtain ⟨i, hiR, hne⟩ := hxy
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      simp only [unitFac, dif_neg hiR, Matrix.one_apply, if_neg hne]

lemma supported_mem_span {O : QOp n} {R : Finset (Fin n)} (hO : SupportedOn O R) :
    O ∈ Submodule.span ℂ (pauliSet R) := by
  obtain ⟨f, hf⟩ := hO
  have hO : O = ∑ u : ↥R → Fin 2, ∑ v : ↥R → Fin 2, f u v • tens (unitFac R u v) := by
    ext x y
    rw [hf]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tens, Matrix.of_apply,
      prod_unitFac, mul_ite, mul_one, mul_zero]
    by_cases hxy : ∀ i, i ∉ R → x i = y i
    · rw [if_pos hxy]
      rw [Finset.sum_eq_single (restr R x)]
      · rw [Finset.sum_eq_single (restr R y)]
        · rw [if_pos ⟨rfl, rfl, hxy⟩]
        · intro v _ hv
          rw [if_neg]
          rintro ⟨-, h2, -⟩
          exact hv h2
        · intro h; exact absurd (Finset.mem_univ _) h
      · intro u _ hu
        refine Finset.sum_eq_zero fun v _ => ?_
        rw [if_neg]
        rintro ⟨h1, -, -⟩
        exact hu h1
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hxy]
      symm
      refine Finset.sum_eq_zero fun u _ => Finset.sum_eq_zero fun v _ => ?_
      rw [if_neg]
      rintro ⟨-, -, h3⟩
      exact hxy h3
  rw [hO]
  exact Submodule.sum_mem _ fun u _ => Submodule.sum_mem _ fun v _ =>
    Submodule.smul_mem _ _ (tens_unitFac_mem R u v)

end span

end CQAux39

open CQAux39

theorem solution {n : ℕ} (C : StabilizerCode n) (hC : C.IsValid) (d : ℕ)
    (hd : C.DistanceAtLeast d) (R : Finset (Fin n)) (hR : AllComponentsSmall C.checkGraph R d)
    (O₁ O₂ : QOp n) (h₁ : SupportedOn O₁ R) (h₂ : SupportedOn O₂ R) (s : C.Syn) :
    ∃ μ : ℂ, C.codeProj * O₂ᴴ * C.proj s * O₁ * C.codeProj = μ • C.codeProj := by
  have hcomm := hC.1
  -- the statement for Pauli words supported on `R`
  have hpauli : ∀ p₁ p₂ : PauliWord n, pauliSupp p₁ ⊆ R → pauliSupp p₂ ⊆ R →
      ∃ μ : ℂ, C.codeProj * (pauliOp p₂)ᴴ * C.proj s * pauliOp p₁ * C.codeProj =
        μ • C.codeProj := by
    intro p₁ p₂ hp₁ hp₂
    set t : Fin C.m → Bool := fun j => xor (s.1 j) (C.syndromeOf p₁ j) with ht
    have hpush : C.synProj s.1 * pauliOp p₁ = pauliOp p₁ * C.synProj t := by
      rw [pauli_synProj C p₁ t]
      congr 2
      funext j
      simp [ht]
    have e1 : C.codeProj * (pauliOp p₂)ᴴ * C.proj s * pauliOp p₁ * C.codeProj =
        C.codeProj * (pauliOp p₂ * pauliOp p₁) * (C.synProj t * C.codeProj) := by
      rw [pauliOp_conjTranspose, StabilizerCode.proj, Matrix.mul_assoc _ (C.synProj s.1), hpush]
      simp only [Matrix.mul_assoc]
    rw [e1, synProj_mul_codeProj' C hcomm]
    split_ifs with htz
    · rw [pauliOp_mul, Matrix.mul_smul, Matrix.smul_mul]
      set q : PauliWord n := fun i => pxor (p₂ i) (p₁ i) with hq
      have hqR : pauliSupp q ⊆ R := by
        intro i hi
        rw [mem_pauliSupp] at hi
        by_contra hiR
        have h1 : p₁ i = 0 := by
          by_contra h; exact hiR (hp₁ ((mem_pauliSupp _ _).mpr h))
        have h2 : p₂ i = 0 := by
          by_contra h; exact hiR (hp₂ ((mem_pauliSupp _ _).mpr h))
        apply hi
        simp only [hq, h1, h2]
        rfl
      rw [codeProj_pauli_codeProj C hcomm q]
      split_ifs with hsq
      · obtain ⟨μ, hμ⟩ := scalar_aux C hC hd hR _ q le_rfl hqR hsq
        refine ⟨(∏ i, ph (p₂ i) (p₁ i)) * μ, ?_⟩
        have hqP : pauliOp q * C.codeProj = μ • C.codeProj := by
          rw [← hμ, codeProj_comm_of_syn C q hsq, Matrix.mul_assoc, codeProj_idem C hcomm]
        rw [hqP, smul_smul]
      · exact ⟨0, by simp⟩
    · exact ⟨0, by simp⟩
  -- extend linearly in `O₁`
  have hspan₁ : ∀ p₂ : PauliWord n, pauliSupp p₂ ⊆ R → ∀ O ∈ Submodule.span ℂ (pauliSet R),
      ∃ μ : ℂ, C.codeProj * (pauliOp p₂)ᴴ * C.proj s * O * C.codeProj = μ • C.codeProj := by
    intro p₂ hp₂ O hO
    induction hO using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p₁, hp₁, rfl⟩ := hx
      exact hpauli p₁ p₂ hp₁ hp₂
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨μ, hμ⟩ := hx
      obtain ⟨ν, hν⟩ := hy
      refine ⟨μ + ν, ?_⟩
      rw [Matrix.mul_add, Matrix.add_mul, hμ, hν, add_smul]
    | smul a x _ hx =>
      obtain ⟨μ, hμ⟩ := hx
      refine ⟨a * μ, ?_⟩
      rw [Matrix.mul_smul, Matrix.smul_mul, hμ, smul_smul]
  have hO₁ := supported_mem_span h₁
  -- extend in `O₂`
  have hspan₂ : ∀ O ∈ Submodule.span ℂ (pauliSet R),
      ∃ μ : ℂ, C.codeProj * Oᴴ * C.proj s * O₁ * C.codeProj = μ • C.codeProj := by
    intro O hO
    induction hO using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨p₂, hp₂, rfl⟩ := hx
      exact hspan₁ p₂ hp₂ O₁ hO₁
    | zero => exact ⟨0, by simp⟩
    | add x y _ _ hx hy =>
      obtain ⟨μ, hμ⟩ := hx
      obtain ⟨ν, hν⟩ := hy
      refine ⟨μ + ν, ?_⟩
      rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, Matrix.add_mul,
        Matrix.add_mul, hμ, hν, add_smul]
    | smul a x _ hx =>
      obtain ⟨μ, hμ⟩ := hx
      refine ⟨star a * μ, ?_⟩
      rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_mul,
        Matrix.smul_mul, hμ, smul_smul]
  exact hspan₂ O₂ (supported_mem_span h₂)
