-- Prove2me | solution 1 for SignSymRat.Hierarchy.lemma_4_2
-- status  : ACCEPTED   (prove)
-- author  : @Yasufumi Nakata
-- created : 2026-12-02T17:30:22.092407+00:00
-- url     : https://prove2.me/submissions/b704ee68-d668-4986-a453-d87a4f00af30

import Definitions.hex_02.hex_0f.Def_SignSymRat_Hierarchy_SignSym
import Mathlib.Topology.Algebra.MvPolynomial
import Mathlib.Algebra.Ring.SumsOfSquares
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Data.EReal.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
set_option autoImplicit false
set_option maxHeartbeats 2000000
open MvPolynomial
open SignSymRat.Hierarchy

private theorem sign_product {n : ℕ} (r : Fin n → ZMod 2) (α : Fin n →₀ ℕ) :
    (∏ i : Fin n, ((-1 : ℝ) ^ (r i).val) ^ α i) = (-1 : ℝ) ^ (pair r α).val := by
  simp_rw [← pow_mul]
  rw [Finset.prod_pow_eq_pow_sum]
  have hpair : ((∑ i : Fin n, (r i).val * α i : ℕ) : ZMod 2) = pair r α := by
    simp [pair, Nat.cast_sum, Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [neg_one_pow_eq_pow_mod_two, ← ZMod.val_natCast 2, hpair]

private theorem theta_monomial {n : ℕ} (r : Fin n → ZMod 2) (α : Fin n →₀ ℕ) (c : ℝ) :
    theta r (monomial α c) = C ((-1 : ℝ) ^ (pair r α).val) * monomial α c := by
  unfold theta
  rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
  rw [Finsupp.prod_fintype _ _ (fun _ => pow_zero _),
      Finsupp.prod_fintype _ _ (fun _ => pow_zero _)]
  simp_rw [mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, sign_product]
  change C c * (C ((-1 : ℝ) ^ (pair r α).val) * _) = _
  ring

private theorem theta_fixed {n : ℕ} (r : Fin n → ZMod 2) (f : MvPolynomial (Fin n) ℝ)
    (h : ∀ α ∈ f.support, pair r α = 0) : theta r f = f := by
  conv_lhs => rw [f.as_sum]
  unfold theta
  rw [map_sum]
  conv_rhs => rw [f.as_sum]
  apply Finset.sum_congr rfl
  intro α hα
  change theta r (monomial α (coeff α f)) = _
  rw [theta_monomial, h α hα]
  simp

private theorem eval_theta {n : ℕ} (r : Fin n → ZMod 2)
    (f : MvPolynomial (Fin n) ℝ) (x : Fin n → ℝ) :
    eval x (theta r f) = eval (flip r x) f := by
  unfold theta
  rw [MvPolynomial.map_aeval]
  congr 1
  ext i <;> simp [SignSymRat.Hierarchy.flip]

private theorem flip_involutive {n : ℕ} (r : Fin n → ZMod 2) :
    Function.Involutive (flip r) := by
  intro x
  ext i
  dsimp [SignSymRat.Hierarchy.flip]
  have h : ((-1 : ℝ) ^ (r i).val) ^ 2 = 1 := by
    rw [← pow_mul, Nat.mul_comm, pow_mul]
    norm_num
  rw [← mul_assoc, ← pow_two, h, one_mul]
theorem solution {n m N : ℕ} (P : SRFO n m N) [NeZero N]
    (hN : 2 ≤ N) (hA : P.Assumption11) :
    ∀ i : Fin N, ∀ r ∈ signSym (P.Aset i),
      flip r '' P.K = P.K ∧ theta r (P.p i) = P.p i ∧ theta r (P.q i) = P.q i := by
  classical
  intro i r hr
  have hpair := (Finset.mem_filter.mp hr).2
  have hps : (P.p i).support ⊆ P.Aset i := by
    intro α hα
    by_cases hi : i = 0
    · subst i
      rw [SRFO.Aset, if_pos rfl]
      exact Finset.mem_union_left _ (Finset.mem_union_left _ hα)
    · simp only [SRFO.Aset, hi, if_false, SRFO.Arest, Finset.mem_union]
      exact Or.inl (Or.inl hα)
  have hqs : (P.q i).support ⊆ P.Aset i := by
    intro α hα
    by_cases hi : i = 0
    · subst i
      rw [SRFO.Aset, if_pos rfl]
      exact Finset.mem_union_left _ (Finset.mem_union_right _ hα)
    · simp only [SRFO.Aset, hi, if_false, SRFO.Arest, Finset.mem_union]
      exact Or.inl (Or.inr hα)
  have hgs : ∀ j : Fin m, (P.g j).support ⊆ P.Aset i := by
    intro j α hα
    have hrest : ∀ k : Fin N, α ∈ P.Arest k := by
      intro k
      apply Finset.mem_union_right
      exact Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ j, hα⟩
    by_cases hi : i = 0
    · subst i
      rw [SRFO.Aset, if_pos rfl]
      apply Finset.mem_union_right
      let k : Fin N := ⟨1, by omega⟩
      have hk : k ≠ 0 := by
        intro heq
        have := congrArg Fin.val heq
        simp [k] at this
      exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_erase.mpr ⟨hk, Finset.mem_univ k⟩, hrest k⟩
    · simpa only [SRFO.Aset, hi, if_false] using hrest i
  have hp : theta r (P.p i) = P.p i := theta_fixed r _ (fun α hα => hpair α (hps hα))
  have hq : theta r (P.q i) = P.q i := theta_fixed r _ (fun α hα => hpair α (hqs hα))
  have hg : ∀ j : Fin m, theta r (P.g j) = P.g j := by
    intro j
    exact theta_fixed r _ (fun α hα => hpair α (hgs j hα))
  have hflip : ∀ x ∈ P.K, flip r x ∈ P.K := by
    intro x hx j
    rw [← eval_theta, hg j]
    exact hx j
  refine ⟨?_, hp, hq⟩
  apply Set.Subset.antisymm
  · rintro y ⟨x, hx, rfl⟩
    exact hflip x hx
  · intro y hy
    exact ⟨flip r y, hflip y hy, flip_involutive r y⟩
