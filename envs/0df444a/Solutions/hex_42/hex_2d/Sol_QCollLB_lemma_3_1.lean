-- Prove2me | solution 1 for QCollLB.lemma_3_1
-- status  : ACCEPTED   (prove)
-- author  : @kaiyue
-- created : 2026-12-14T11:51:59.335974+00:00
-- url     : https://prove2.me/submissions/19a4ede0-3085-4546-9cd3-a22b613540dc

import Mathlib
import Definitions.hex_1e.hex_c7.Def_QCollLB_OneRound

open QCollLB
open QAlgorithms

namespace P2M_422d3945

lemma rootPow_eq {q : ℕ} [NeZero q] (a : ZMod q) :
    SelectiveDPT.rootPow q a = ZMod.stdAddChar a := by
  rw [ZMod.stdAddChar_apply, ZMod.toCircle_apply]
  rfl

lemma addChar_sum {A M ι : Type*} [AddCommMonoid A] [CommMonoid M] (ψ : AddChar A M)
    (s : Finset ι) (f : ι → A) : ψ (∑ i ∈ s, f i) = ∏ i ∈ s, ψ (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, AddChar.map_add_eq_mul, ih]

lemma act_sum {ι α : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℂ) (s : Finset α)
    (c : α → ℂ) (v : α → EuclideanSpace ℂ ι) :
    act M (∑ a ∈ s, c a • v a) = ∑ a ∈ s, c a • act M (v a) := by
  have h : ∀ w, act M w = Matrix.toEuclideanLin M w := fun w => rfl
  simp only [h, map_sum, map_smul]

/-- The phase of the parallel oracle regroups by fibres of the index map. -/
lemma phase_regroup {n q t b : ℕ} [NeZero q] (x : Fin n → ZMod q)
    (p : ((Fin t → Fin n) × (Fin t → ZMod q)) × Fin b) :
    (∏ j, SelectiveDPT.rootPow q (p.1.2 j * x (p.1.1 j))) =
     ∏ i ∈ Finset.univ.filter (fun i => (∑ j ∈ Finset.univ.filter (fun j => p.1.1 j = i), p.1.2 j) ≠ 0),
            SelectiveDPT.rootPow q ((∑ j ∈ Finset.univ.filter (fun j => p.1.1 j = i), p.1.2 j) * x i) := by
  simp only [rootPow_eq]
  rw [← addChar_sum, ← addChar_sum]
  congr 1
  rw [Finset.sum_filter_of_ne (fun i _ h => by intro h0; apply h; rw [h0, zero_mul])]
  simp only [Finset.sum_mul, Finset.sum_filter]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  simp only [ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, if_true]

end P2M_422d3945

open P2M_422d3945

theorem solution {n q t b : ℕ} [NeZero q] (A : OneRoundAlg n q t b) :
    ∃ (α : Type) (_ : Fintype α)
      (u : α → EuclideanSpace ℂ (((Fin t → Fin n) × (Fin t → ZMod q)) × Fin b))
      (σ : α → Fin n → ZMod q),
      (∀ a a', a ≠ a' → inner ℂ (u a) (u a') = 0) ∧
      ∑ a, ‖u a‖ ^ 2 = 1 ∧
      (∀ a, (Finset.univ.filter fun i => σ a i ≠ 0).card ≤ t) ∧
      ∀ x : Fin n → ZMod q,
        act (Matrix.kronecker (parPhaseOracle x) (1 : Matrix (Fin b) (Fin b) ℂ))
            (A.stateAt (parPhaseOracle x) 0) =
          ∑ a, (∏ i ∈ Finset.univ.filter (fun i => σ a i ≠ 0),
            SelectiveDPT.rootPow q (σ a i * x i)) • u a ∧
        A.finalState (parPhaseOracle x) =
          ∑ a, (∏ i ∈ Finset.univ.filter (fun i => σ a i ≠ 0),
            SelectiveDPT.rootPow q (σ a i * x i)) • act (A.U 1 : Matrix _ _ ℂ) (u a) := by
  set ψ := act (A.U 0 : Matrix _ _ ℂ) A.start with hψ
  have hψn : ‖ψ‖ = 1 := by
    rw [hψ, act_norm_of_mem_unitaryGroup (A.U 0).2, A.start_unit]
  have h0 : ∀ O, A.stateAt O 0 = ψ := fun O => rfl
  have hfin : ∀ O, A.finalState O = act (A.U 1 : Matrix _ _ ℂ)
      (act (Matrix.kronecker O (1 : Matrix (Fin b) (Fin b) ℂ)) (A.stateAt O 0)) := fun O => rfl
  refine ⟨((Fin t → Fin n) × (Fin t → ZMod q)) × Fin b, inferInstance,
    fun a => EuclideanSpace.single a (ψ a),
    fun a l => ∑ j ∈ Finset.univ.filter (fun j => a.1.1 j = l), a.1.2 j, ?_, ?_, ?_, ?_⟩
  · intro a a' h
    simp [EuclideanSpace.inner_single_left, h]
  · simp only [PiLp.norm_single]
    rw [← EuclideanSpace.norm_sq_eq, hψn, one_pow]
  · intro a
    calc (Finset.univ.filter fun i =>
          (∑ j ∈ Finset.univ.filter (fun j => a.1.1 j = i), a.1.2 j) ≠ 0).card
        ≤ (Finset.univ.image a.1.1).card := by
          apply Finset.card_le_card
          intro i hi
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
          simp only [Finset.mem_image, Finset.mem_univ, true_and]
          by_contra hne
          apply hi
          apply Finset.sum_eq_zero
          intro j hj
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hj
          exact absurd ⟨j, hj⟩ hne
      _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_image_le
      _ = t := by simp
  · intro x
    have hk : Matrix.kronecker (parPhaseOracle (t := t) x) (1 : Matrix (Fin b) (Fin b) ℂ) =
        Matrix.diagonal (fun p : ((Fin t → Fin n) × (Fin t → ZMod q)) × Fin b =>
          (∏ j, SelectiveDPT.rootPow q (p.1.2 j * x (p.1.1 j))) * 1) := by
      rw [parPhaseOracle, ← Matrix.diagonal_one]
      exact Matrix.diagonal_kronecker_diagonal _ _
    have key : act (Matrix.kronecker (parPhaseOracle (t := t) x) (1 : Matrix (Fin b) (Fin b) ℂ)) ψ =
        ∑ a, (∏ i ∈ Finset.univ.filter (fun i =>
            (∑ j ∈ Finset.univ.filter (fun j => a.1.1 j = i), a.1.2 j) ≠ 0),
          SelectiveDPT.rootPow q
            ((∑ j ∈ Finset.univ.filter (fun j => a.1.1 j = i), a.1.2 j) * x i)) •
          EuclideanSpace.single a (ψ a) := by
      rw [hk]
      ext p
      simp only [act, Matrix.mulVec_diagonal, mul_one, PiLp.toLp_apply]
      rw [WithLp.ofLp_sum]
      simp only [Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
      rw [Finset.sum_eq_single p]
      · rw [phase_regroup x p]
        simp
      · intro a _ hap
        simp [Ne.symm hap]
      · simp
    refine ⟨?_, ?_⟩
    · rw [h0]; exact key
    · rw [hfin, h0, key, act_sum]
