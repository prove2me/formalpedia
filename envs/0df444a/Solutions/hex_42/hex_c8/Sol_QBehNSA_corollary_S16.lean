-- Prove2me | solution 1 for QBehNSA.corollary_S16
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T20:54:35.020606+00:00
-- url     : https://prove2.me/submissions/f6b29559-db37-406b-8273-e91fb735e332

import Mathlib
import Definitions.hex_38.hex_ef.Def_QBehNSA_Models
import Definitions.hex_9d.hex_30.Def_QBehNSA_Semialgebraic
import Theorems.hex_2f.hex_03.Thm_QBehNSA_corollary_S8

open QBehNSA
open scoped InnerProductSpace ComplexOrder

set_option linter.deprecated false

/-- Input embedding `Fin 4 → Fin n`. -/
private def s16e (n : ℕ) (h : 4 ≤ n) : Fin 4 → Fin n := Fin.castLE h

/-- Input retraction `Fin n → Fin 4`. -/
private def s16r (n : ℕ) : Fin n → Fin 4 := fun i => if hi : (i : ℕ) < 4 then ⟨i, hi⟩ else 0

private lemma s16r_e (n : ℕ) (h : 4 ≤ n) (i : Fin 4) : s16r n (s16e n h i) = i := by
  simp [s16r, s16e, Fin.castLE, i.isLt]

/-- Coarse-graining of outcomes: `0 ↦ 0`, everything else `↦ 1`. -/
private def s16cg (m : ℕ) : Fin m → Fin 2 := fun a => if (a : ℕ) = 0 then 0 else 1

/-- Embedding of binary four-input behaviors. -/
private noncomputable def s16ι (nA nB mA mB : ℕ) (p : Behavior (Fin 4) (Fin 4) 2 2) :
    Behavior (Fin nA) (Fin nB) mA mB := fun x =>
  if h : (x.1 : ℕ) < 2 ∧ (x.2.1 : ℕ) < 2 then
    p (⟨x.1, h.1⟩, ⟨x.2.1, h.2⟩, s16r nA x.2.2.1, s16r nB x.2.2.2) else 0

/-- Restriction to the first four inputs, with outcome coarse-graining. -/
private noncomputable def s16R (nA nB mA mB : ℕ) (hA : 4 ≤ nA) (hB : 4 ≤ nB)
    (q : Behavior (Fin nA) (Fin nB) mA mB) : Behavior (Fin 4) (Fin 4) 2 2 := fun x =>
  ∑ a' : Fin mA, ∑ b' : Fin mB,
    if s16cg mA a' = x.1 ∧ s16cg mB b' = x.2.1 then q (a', b', s16e nA hA x.2.2.1, s16e nB hB x.2.2.2)
    else 0

private lemma s16_sum_two {M : Type*} [AddCommMonoid M] (m : ℕ) (hm : 2 ≤ m) (f : Fin m → M)
    (hf : ∀ a : Fin m, 2 ≤ (a : ℕ) → f a = 0) :
    ∑ a, f a = f ⟨0, by omega⟩ + f ⟨1, by omega⟩ := by
  have hsub : ({⟨0, by omega⟩, ⟨1, by omega⟩} : Finset (Fin m)) ⊆ Finset.univ :=
    Finset.subset_univ _
  rw [← Finset.sum_subset hsub (fun a _ ha => hf a (by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or, Fin.ext_iff] at ha
    omega))]
  rw [Finset.sum_pair (by simp [Fin.ext_iff])]

private lemma s16_Rι (nA nB mA mB : ℕ) (hA : 4 ≤ nA) (hB : 4 ≤ nB) (hmA : 2 ≤ mA) (hmB : 2 ≤ mB)
    (p : Behavior (Fin 4) (Fin 4) 2 2) : s16R nA nB mA mB hA hB (s16ι nA nB mA mB p) = p := by
  funext ⟨a, b, i, j⟩
  simp only [s16R]
  rw [s16_sum_two mA hmA _ (fun a' ha' => Finset.sum_eq_zero (fun b' _ => by
    simp [s16ι, show ¬ ((a' : ℕ) < 2) from by omega]))]
  rw [s16_sum_two mB hmB _ (fun b' hb' => by simp [s16ι, show ¬ ((b' : ℕ) < 2) from by omega]),
    s16_sum_two mB hmB _ (fun b' hb' => by simp [s16ι, show ¬ ((b' : ℕ) < 2) from by omega])]
  simp only [s16ι, s16cg, s16r_e]
  fin_cases a <;> fin_cases b <;> simp

/-- Preimages of semialgebraic sets under polynomial maps are semialgebraic. -/
private lemma s16_preimage {ι κ : Type} [Fintype ι] [Fintype κ] (F : (ι → ℝ) → (κ → ℝ))
    (P : κ → MvPolynomial ι ℝ) (hP : ∀ p y, F p y = MvPolynomial.eval p (P y))
    (S : Set (κ → ℝ)) (hS : IsSemialgebraic S) : IsSemialgebraic (F ⁻¹' S) := by
  obtain ⟨N, f, sv, rfl⟩ := hS
  refine ⟨N, fun r => MvPolynomial.bind₁ P (f r), sv, ?_⟩
  have key : ∀ (g : MvPolynomial κ ℝ) (p : ι → ℝ),
      MvPolynomial.eval p (MvPolynomial.bind₁ P g) = MvPolynomial.eval (F p) g := by
    intro g p
    induction g using MvPolynomial.induction_on with
    | C a => simp
    | add g h hg hh => simp [hg, hh]
    | mul_X g y hg => simp [hg, hP]
  ext p
  simp only [Set.mem_preimage, Set.mem_setOf_eq, key]

private lemma s16ι_poly (nA nB mA mB : ℕ) : ∃ P : (Fin mA × Fin mB × Fin nA × Fin nB) →
    MvPolynomial (Fin 2 × Fin 2 × Fin 4 × Fin 4) ℝ,
    ∀ p y, s16ι nA nB mA mB p y = MvPolynomial.eval p (P y) := by
  refine ⟨fun y => if h : (y.1 : ℕ) < 2 ∧ (y.2.1 : ℕ) < 2 then
    MvPolynomial.X (⟨y.1, h.1⟩, ⟨y.2.1, h.2⟩, s16r nA y.2.2.1, s16r nB y.2.2.2) else 0, ?_⟩
  intro p y
  simp only [s16ι]
  split_ifs <;> simp

private lemma s16ι_cont (nA nB mA mB : ℕ) : Continuous (s16ι nA nB mA mB) := by
  apply continuous_pi
  intro y
  simp only [s16ι]
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

private lemma s16R_cont (nA nB mA mB : ℕ) (hA : 4 ≤ nA) (hB : 4 ≤ nB) :
    Continuous (s16R nA nB mA mB hA hB) := by
  apply continuous_pi
  intro x
  simp only [s16R]
  refine continuous_finset_sum _ (fun a' _ => continuous_finset_sum _ (fun b' _ => ?_))
  split_ifs
  · exact continuous_apply _
  · exact continuous_const

private lemma s16_kron_zero_left {n m : Type} (B : Matrix m m ℂ) :
    Matrix.kroneckerMap (· * ·) (0 : Matrix n n ℂ) B = 0 := by
  ext x y; simp [Matrix.kroneckerMap_apply]

private lemma s16_kron_zero_right {n m : Type} (A : Matrix n n ℂ) :
    Matrix.kroneckerMap (· * ·) A (0 : Matrix m m ℂ) = 0 := by
  ext x y; simp [Matrix.kroneckerMap_apply]

private lemma s16_kron_sum {n m α β : Type} [Fintype α] [Fintype β] (A : α → Matrix n n ℂ)
    (B : β → Matrix m m ℂ) :
    Matrix.kroneckerMap (· * ·) (∑ x, A x) (∑ y, B y) =
      ∑ x, ∑ y, Matrix.kroneckerMap (· * ·) (A x) (B y) := by
  ext u v
  simp only [Matrix.kroneckerMap_apply, Matrix.sum_apply, Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_comm

private lemma s16_Eq (nA nB mA mB : ℕ) (hmA : 2 ≤ mA) (hmB : 2 ≤ mB)
    (p : Behavior (Fin 4) (Fin 4) 2 2) (hp : p ∈ Cq (Fin 4) (Fin 4) 2 2) :
    s16ι nA nB mA mB p ∈ Cq (Fin nA) (Fin nB) mA mB := by
  obtain ⟨dA, dB, ρ, E, G, hρ, hE, hG, hv⟩ := hp
  refine ⟨dA, dB, ρ, fun i a => if h : (a : ℕ) < 2 then E (s16r nA i) ⟨a, h⟩ else 0,
    fun j b => if h : (b : ℕ) < 2 then G (s16r nB j) ⟨b, h⟩ else 0, hρ,
    fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · intro a
    dsimp only
    split_ifs
    · exact (hE _).1 _
    · exact Matrix.PosSemidef.zero
  · rw [s16_sum_two mA hmA _ (fun a ha => by simp [show ¬ ((a : ℕ) < 2) from by omega])]
    have h := (hE (s16r nA i)).2
    rw [Fin.sum_univ_two] at h
    simpa using h
  · intro b
    dsimp only
    split_ifs
    · exact (hG _).1 _
    · exact Matrix.PosSemidef.zero
  · rw [s16_sum_two mB hmB _ (fun b hb => by simp [show ¬ ((b : ℕ) < 2) from by omega])]
    have h := (hG (s16r nB j)).2
    rw [Fin.sum_univ_two] at h
    simpa using h
  · intro a b i j
    simp only [s16ι]
    by_cases ha : (a : ℕ) < 2 <;> by_cases hb : (b : ℕ) < 2
    · rw [dif_pos ⟨ha, hb⟩, dif_pos ha, dif_pos hb]
      exact hv _ _ _ _
    · rw [dif_neg (fun h => hb h.2), dif_neg hb, s16_kron_zero_right]
      simp
    · rw [dif_neg (fun h => ha h.1), dif_neg ha, s16_kron_zero_left]
      simp
    · rw [dif_neg (fun h => ha h.1), dif_neg ha, s16_kron_zero_left]
      simp

private lemma s16_Rq (nA nB mA mB : ℕ) (hA : 4 ≤ nA) (hB : 4 ≤ nB)
    (q : Behavior (Fin nA) (Fin nB) mA mB) (hq : q ∈ Cq (Fin nA) (Fin nB) mA mB) :
    s16R nA nB mA mB hA hB q ∈ Cq (Fin 4) (Fin 4) 2 2 := by
  obtain ⟨dA, dB, ρ, E, G, hρ, hE, hG, hv⟩ := hq
  refine ⟨dA, dB, ρ, fun i a => ∑ a', if s16cg mA a' = a then E (s16e nA hA i) a' else 0,
    fun j b => ∑ b', if s16cg mB b' = b then G (s16e nB hB j) b' else 0, hρ,
    fun i => ⟨?_, ?_⟩, fun j => ⟨?_, ?_⟩, ?_⟩
  · intro a
    refine Matrix.posSemidef_sum _ (fun a' _ => ?_)
    split_ifs
    · exact (hE _).1 _
    · exact Matrix.PosSemidef.zero
  · rw [Finset.sum_comm]
    rw [← (hE (s16e nA hA i)).2]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  · intro b
    refine Matrix.posSemidef_sum _ (fun b' _ => ?_)
    split_ifs
    · exact (hG _).1 _
    · exact Matrix.PosSemidef.zero
  · rw [Finset.sum_comm]
    rw [← (hG (s16e nB hB j)).2]
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    rw [Finset.sum_ite_eq]
    simp
  · intro a b i j
    rw [s16_kron_sum, Matrix.mul_sum, Matrix.trace_sum]
    simp only [s16R]
    push_cast
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    rw [Matrix.mul_sum, Matrix.trace_sum]
    refine Finset.sum_congr rfl (fun b' _ => ?_)
    by_cases ha : s16cg mA a' = a <;> by_cases hb : s16cg mB b' = b
    · rw [if_pos ⟨ha, hb⟩, if_pos ha, if_pos hb]
      exact hv _ _ _ _
    · rw [if_neg (fun h => hb h.2), if_neg hb, s16_kron_zero_right]
      simp
    · rw [if_neg (fun h => ha h.1), if_neg ha, s16_kron_zero_left]
      simp
    · rw [if_neg (fun h => ha h.1), if_neg ha, s16_kron_zero_left]
      simp


private lemma s16_outcome_proj {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] (A : H →L[ℂ] H) (hA : IsStarProjection A) (a : Fin 2) : IsStarProjection (outcomeOp A a) := by
  unfold outcomeOp
  split_ifs
  · exact hA
  · exact hA.one_sub

private lemma s16_outcome_comm {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (A B : H →L[ℂ] H) (h : A * B = B * A) (a b : Fin 2) :
    outcomeOp A a * outcomeOp B b = outcomeOp B b * outcomeOp A a := by
  unfold outcomeOp
  split_ifs
  · exact h
  · simp only [mul_sub, sub_mul, one_mul, mul_one, h]
  · simp only [mul_sub, sub_mul, one_mul, mul_one, h]
  · simp only [mul_sub, sub_mul, one_mul, mul_one, h]
    abel

private lemma s16_Eqc (nA nB mA mB : ℕ) (hmA : 2 ≤ mA) (hmB : 2 ≤ mB)
    (p : Behavior (Fin 4) (Fin 4) 2 2) (hp : p ∈ Cqc (Fin 4) (Fin 4)) :
    s16ι nA nB mA mB p ∈ CqcPVM (Fin nA) (Fin nB) mA mB := by
  obtain ⟨H, i1, i2, i3, ψ, A, B, hψ, hA, hB, hcomm, hv⟩ := hp
  refine ⟨H, i1, i2, i3, ψ,
    fun i a => if h : (a : ℕ) < 2 then outcomeOp (A (s16r nA i)) ⟨a, h⟩ else 0,
    fun j b => if h : (b : ℕ) < 2 then outcomeOp (B (s16r nB j)) ⟨b, h⟩ else 0, hψ,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i a
    dsimp only
    split_ifs
    · exact s16_outcome_proj _ (hA _) _
    · exact IsStarProjection.zero _
  · intro i
    rw [s16_sum_two mA hmA _ (fun a ha => by simp [show ¬ ((a : ℕ) < 2) from by omega])]
    simp [outcomeOp]
  · intro j b
    dsimp only
    split_ifs
    · exact s16_outcome_proj _ (hB _) _
    · exact IsStarProjection.zero _
  · intro j
    rw [s16_sum_two mB hmB _ (fun b hb => by simp [show ¬ ((b : ℕ) < 2) from by omega])]
    simp [outcomeOp]
  · intro i a j b
    dsimp only
    split_ifs
    · exact s16_outcome_comm _ _ (hcomm _ _) _ _
    · simp
    · simp
    · simp
  · intro a b i j
    simp only [s16ι]
    by_cases ha : (a : ℕ) < 2 <;> by_cases hb : (b : ℕ) < 2
    · rw [dif_pos ⟨ha, hb⟩, dif_pos ha, dif_pos hb]
      exact hv _ _ _ _
    · rw [dif_neg (fun h => hb h.2), dif_neg hb]
      simp
    · rw [dif_neg (fun h => ha h.1), dif_neg ha]
      simp
    · rw [dif_neg (fun h => ha h.1), dif_neg ha]
      simp

private lemma s16_coarse {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] (m : ℕ)
    (hm : 2 ≤ m) (E : Fin m → H →L[ℂ] H) (hEs : ∑ a, E a = 1) (a : Fin 2) :
    outcomeOp (1 - E ⟨0, by omega⟩) a = ∑ a', if s16cg m a' = a then E a' else 0 := by
  have h0 : (∑ a', if s16cg m a' = 0 then E a' else 0) = E ⟨0, by omega⟩ := by
    rw [Finset.sum_eq_single ⟨0, by omega⟩]
    · simp [s16cg]
    · intro a' _ ha'
      have : (a' : ℕ) ≠ 0 := fun h => ha' (Fin.ext h)
      simp [s16cg, this]
    · intro h; exact absurd (Finset.mem_univ _) h
  have hsplit : (∑ a', if s16cg m a' = 1 then E a' else 0) +
      (∑ a', if s16cg m a' = 0 then E a' else 0) = 1 := by
    rw [← Finset.sum_add_distrib, ← hEs]
    refine Finset.sum_congr rfl (fun a' _ => ?_)
    unfold s16cg
    split_ifs <;> simp_all
  unfold outcomeOp
  split_ifs with ha
  · subst ha
    rw [← hsplit, h0]
    abel
  · have ha0 : a = 0 := by omega
    subst ha0
    rw [h0]
    abel

private lemma s16_Rqc (nA nB mA mB : ℕ) (hA : 4 ≤ nA) (hB : 4 ≤ nB) (hmA : 2 ≤ mA) (hmB : 2 ≤ mB)
    (q : Behavior (Fin nA) (Fin nB) mA mB) (hq : q ∈ CqcPVM (Fin nA) (Fin nB) mA mB) :
    s16R nA nB mA mB hA hB q ∈ Cqc (Fin 4) (Fin 4) := by
  obtain ⟨H, i1, i2, i3, ψ, E, G, hψ, hE, hEs, hG, hGs, hcomm, hv⟩ := hq
  refine ⟨H, i1, i2, i3, ψ, fun i => 1 - E (s16e nA hA i) ⟨0, by omega⟩,
    fun j => 1 - G (s16e nB hB j) ⟨0, by omega⟩, hψ, fun i => (hE _ _).one_sub,
    fun j => (hG _ _).one_sub, ?_, ?_⟩
  · intro i j
    simp only [mul_sub, sub_mul, one_mul, mul_one, hcomm]
    abel
  · intro a b i j
    rw [s16_coarse mA hmA _ (hEs _) a, s16_coarse mB hmB _ (hGs _) b, Finset.sum_mul]
    simp only [Finset.mul_sum, ContinuousLinearMap.sum_apply, inner_sum, s16R]
    push_cast
    refine Finset.sum_congr rfl (fun a' _ => Finset.sum_congr rfl (fun b' _ => ?_))
    by_cases ha : s16cg mA a' = a <;> by_cases hb : s16cg mB b' = b
    · rw [if_pos ⟨ha, hb⟩, if_pos ha, if_pos hb]
      exact hv _ _ _ _
    · rw [if_neg (fun h => hb h.2), if_neg hb]
      simp
    · rw [if_neg (fun h => ha h.1), if_neg ha]
      simp
    · rw [if_neg (fun h => ha h.1), if_neg ha]
      simp


theorem solution (nA nB mA mB : ℕ) (hnA : 4 ≤ nA) (hnB : 4 ≤ nB) (hmA : 2 ≤ mA)
    (hmB : 2 ≤ mB) :
    ¬ IsSemialgebraic (Cq (Fin nA) (Fin nB) mA mB) ∧
      ¬ IsSemialgebraic (Cqa (Fin nA) (Fin nB) mA mB) ∧
      ¬ IsSemialgebraic (CqcPVM (Fin nA) (Fin nB) mA mB) := by
  have small := corollary_S8
  obtain ⟨P, hP⟩ := s16ι_poly nA nB mA mB
  have hpre : ∀ (Cs : Set (Behavior (Fin 4) (Fin 4) 2 2))
      (Cb : Set (Behavior (Fin nA) (Fin nB) mA mB)),
      (∀ p, p ∈ Cs → s16ι nA nB mA mB p ∈ Cb) →
      (∀ q, q ∈ Cb → s16R nA nB mA mB hnA hnB q ∈ Cs) →
      IsSemialgebraic Cb → IsSemialgebraic Cs := by
    intro Cs Cb hE hR hsa
    have e : Cs = s16ι nA nB mA mB ⁻¹' Cb := by
      ext p
      constructor
      · exact hE p
      · intro h
        have := hR _ h
        rwa [s16_Rι nA nB mA mB hnA hnB hmA hmB] at this
    rw [e]
    exact s16_preimage _ P hP _ hsa
  refine ⟨fun h => small.2.1 (hpre _ _ (s16_Eq nA nB mA mB hmA hmB)
      (s16_Rq nA nB mA mB hnA hnB) h), fun h => small.2.2.1 (hpre _ _ ?_ ?_ h),
    fun h => small.2.2.2 (hpre _ _ (s16_Eqc nA nB mA mB hmA hmB)
      (s16_Rqc nA nB mA mB hnA hnB hmA hmB) h)⟩
  · intro p hp
    exact map_mem_closure (s16ι_cont nA nB mA mB) hp (fun x hx => s16_Eq nA nB mA mB hmA hmB x hx)
  · intro q hq
    exact map_mem_closure (s16R_cont nA nB mA mB hnA hnB) hq
      (fun x hx => s16_Rq nA nB mA mB hnA hnB x hx)
