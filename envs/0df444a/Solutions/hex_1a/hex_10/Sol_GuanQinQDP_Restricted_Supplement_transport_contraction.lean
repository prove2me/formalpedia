-- Prove2me | solution 1 for GuanQinQDP.Restricted.Supplement.transport_contraction
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-12-02T00:58:53.258508+00:00
-- url     : https://prove2.me/submissions/8d913c2f-dc88-4e87-a85f-dfb3d9a9706c

import Theorems.hex_66.hex_35.Thm_GuanQinQDP_Restricted_Supplement_signed_unitary_decomposition

section
section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.Transport
open GuanQinQDP.Restricted
open scoped Matrix ComplexOrder

/-- The complement register space. -/
abbrev Cc (n : ℕ) (i : Fin n) : Type := {j : Fin n // j ≠ i} → Qubit

namespace PartA
abbrev Mat (n : ℕ) : Type := Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ

abbrev QMap : Type := Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ

noncomputable def piLin {n : ℕ} (Φ : Fin n → QMap) : Mat n →ₗ[ℂ] Mat n where
  toFun := tensorChannel Φ
  map_add' X Y := by
    ext y y'
    simp only [tensorChannel, piSuperop, Matrix.of_apply, Matrix.add_apply, add_mul,
      Finset.sum_add_distrib]
  map_smul' c X := by
    ext y y'
    simp only [tensorChannel, piSuperop, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
      RingHom.id_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ => Finset.sum_congr rfl fun x' _ => ?_
    ring

theorem piLin_apply {n : ℕ} (Φ : Fin n → QMap) (X : Mat n) (y y' : Fin n → Qubit) :
    piLin Φ X y y' = ∑ x : Fin n → Qubit, ∑ x' : Fin n → Qubit,
      X x x' * ∏ i, Φ i (Matrix.single (x i) (x' i) 1) (y i) (y' i) := rfl

theorem piLin_single {n : ℕ} (Φ : Fin n → QMap) (x x' y y' : Fin n → Qubit) :
    piLin Φ (Matrix.single x x' 1) y y' = ∏ i, Φ i (Matrix.single (x i) (x' i) 1) (y i) (y' i) := by
  rw [piLin_apply]
  rw [Finset.sum_eq_single x]
  · rw [Finset.sum_eq_single x']
    · simp
    · intro b _ hb
      simp [Matrix.single_apply, Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  · intro b _ hb
    apply Finset.sum_eq_zero
    intro c _
    simp [Matrix.single_apply, Ne.symm hb]
  · intro h; exact absurd (Finset.mem_univ _) h

theorem lin_ext {a W : Type} [Fintype a] [DecidableEq a] [AddCommGroup W] [Module ℂ W]
    (f g : Matrix a a ℂ →ₗ[ℂ] W) (h : ∀ i j, f (Matrix.single i j 1) = g (Matrix.single i j 1)) :
    f = g := by
  apply LinearMap.ext
  intro X
  rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  have : Matrix.single i j (X i j) = X i j • Matrix.single i j (1 : ℂ) := by
    ext p q; simp [Matrix.single_apply]
  rw [this, map_smul, map_smul, h]

theorem linear_expand' (F : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ) (ρ : Matrix Qubit Qubit ℂ) :
    F ρ = ∑ c, ∑ d, ρ c d • F (Matrix.single c d 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [← map_smul]
  congr 1
  ext x y
  simp [Matrix.single_apply]

theorem sum_prod_two {n : ℕ} (g : Fin n → Qubit → Qubit → ℂ) :
    ∑ z : Fin n → Qubit, ∑ z' : Fin n → Qubit, ∏ i, g i (z i) (z' i) =
      ∏ i, ∑ q, ∑ q', g i q q' := by
  have h1 : ∀ z : Fin n → Qubit, ∑ z' : Fin n → Qubit, ∏ i, g i (z i) (z' i) =
      ∏ i, ∑ q', g i (z i) q' := by
    intro z
    have e := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Qubit))
      (fun i q' => g i (z i) q')
    rw [Fintype.piFinset_univ] at e
    exact e.symm
  simp only [h1]
  have e := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Qubit))
    (fun i q => ∑ q', g i q q')
  rw [Fintype.piFinset_univ] at e
  exact e.symm

theorem piLin_comp {n : ℕ} (Φ Ψ : Fin n → QMap) :
    piLin Φ ∘ₗ piLin Ψ = piLin (fun j => Φ j ∘ₗ Ψ j) := by
  apply lin_ext
  intro x x'
  ext y y'
  simp only [LinearMap.comp_apply]
  rw [piLin_single, piLin_apply]
  simp only [piLin_single]
  have : ∀ i, (Φ i) (Ψ i (Matrix.single (x i) (x' i) 1)) (y i) (y' i) =
      ∑ q, ∑ q', Ψ i (Matrix.single (x i) (x' i) 1) q q' *
        Φ i (Matrix.single q q' 1) (y i) (y' i) := by
    intro i
    rw [linear_expand' (Φ i)]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [LinearMap.comp_apply, this]
  rw [← sum_prod_two]
  simp only [Finset.prod_mul_distrib]

theorem piLin_id {n : ℕ} : piLin (fun _ : Fin n => (LinearMap.id : QMap)) = LinearMap.id := by
  apply lin_ext
  intro x x'
  ext y y'
  rw [piLin_single]
  simp only [LinearMap.id_apply, Matrix.single_apply, Prod.mk.injEq]
  rw [Finset.prod_boole]
  by_cases h : x = y ∧ x' = y'
  · rw [if_pos, if_pos h]
    intro j _
    exact ⟨congrFun h.1 j, congrFun h.2 j⟩
  · rw [if_neg h, if_neg]
    intro hh
    exact h ⟨funext fun j => (hh j (Finset.mem_univ _)).1, funext fun j => (hh j (Finset.mem_univ _)).2⟩

theorem cp_ref {I J R : Type} [Fintype I] [Fintype J] [Fintype R]
    (Φ : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ) (hΦ : IsCompletelyPositive Φ)
    (X : Matrix (R × I) (R × I) ℂ) (hX : X.PosSemidef) : (idTensorSuperop Φ X).PosSemidef := by
  let ε := Fintype.equivFin R
  have h1 := hΦ (Fintype.card R) (X.submatrix (fun p : Fin (Fintype.card R) × I => (ε.symm p.1, p.2))
    (fun p : Fin (Fintype.card R) × I => (ε.symm p.1, p.2))) (hX.submatrix _)
  have h2 := h1.submatrix (fun p : R × J => (ε p.1, p.2))
  convert h2 using 1
  ext p q
  simp [idTensorSuperop, ε]

theorem cp_comp {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (Φ : Matrix J J ℂ →ₗ[ℂ] Matrix K K ℂ) (Ψ : Matrix I I ℂ →ₗ[ℂ] Matrix J J ℂ)
    (hΦ : IsCompletelyPositive Φ) (hΨ : IsCompletelyPositive Ψ) : IsCompletelyPositive (Φ ∘ₗ Ψ) := by
  intro r X hX
  have := hΦ r _ (hΨ r X hX)
  convert this using 1
  ext p q
  rfl

theorem cp_id {I : Type} [Fintype I] : IsCompletelyPositive (LinearMap.id : Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ) := by
  intro r X hX
  exact hX

theorem piLin_trace {n : ℕ} (A : Fin n → QMap) (hA : ∀ j X, (A j X).trace = X.trace) (X : Mat n) :
    (piLin A X).trace = X.trace := by
  have key : ∀ x x' : Fin n → Qubit, ∑ y : Fin n → Qubit,
      ∏ i, A i (Matrix.single (x i) (x' i) 1) (y i) (y i) = if x = x' then 1 else 0 := by
    intro x x'
    have e := Finset.prod_univ_sum (fun _ : Fin n => (Finset.univ : Finset Qubit))
      (fun i q => A i (Matrix.single (x i) (x' i) 1) q q)
    rw [Fintype.piFinset_univ] at e
    rw [← e]
    have : ∀ i, ∑ q, A i (Matrix.single (x i) (x' i) 1) q q = if x i = x' i then 1 else 0 := by
      intro i
      have := hA i (Matrix.single (x i) (x' i) 1)
      simp only [Matrix.trace, Matrix.diag] at this
      rw [this]
      by_cases hh : x i = x' i
      · rw [if_pos hh, Finset.sum_eq_single (x i)]
        · simp [Matrix.single_apply, hh]
        · intro b _ hb
          simp [Matrix.single_apply, Ne.symm hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      · rw [if_neg hh]
        apply Finset.sum_eq_zero
        intro q _
        rw [Matrix.single_apply, if_neg (fun h2 => hh (h2.1.trans h2.2.symm))]
    simp only [this]
    rw [Finset.prod_boole]
    by_cases h : x = x'
    · subst h; simp
    · rw [if_neg h, if_neg]
      intro hh
      exact h (funext fun j => hh j (Finset.mem_univ _))
  simp only [Matrix.trace, Matrix.diag, piLin_apply]
  rw [Finset.sum_comm]
  have : ∀ x : Fin n → Qubit, ∑ y : Fin n → Qubit, ∑ x' : Fin n → Qubit,
      X x x' * ∏ i, A i (Matrix.single (x i) (x' i) 1) (y i) (y i) = X x x := by
    intro x
    rw [Finset.sum_comm]
    simp only [← Finset.mul_sum, key]
    simp
  simp only [this]

theorem symm_i {n : ℕ} (i : Fin n) (a1 : Qubit) (r : {j : Fin n // j ≠ i} → Qubit) :
    (splitEquiv i).symm (a1, r) i = a1 := by
  simp [splitEquiv, Equiv.piSplitAt]

theorem symm_ne {n : ℕ} (i : Fin n) (a1 : Qubit) (r : {j : Fin n // j ≠ i} → Qubit)
    (j : {j : Fin n // j ≠ i}) : (splitEquiv i).symm (a1, r) j.1 = r j := by
  simp [splitEquiv, Equiv.piSplitAt, j.2]

theorem split_fst {n : ℕ} (i : Fin n) (y : Fin n → Qubit) : (splitEquiv i y).1 = y i := by
  simp [splitEquiv, Equiv.piSplitAt]

theorem sum_split {n : ℕ} (i : Fin n) (f : (Fin n → Qubit) → ℂ) :
    ∑ y, f y = ∑ c : Qubit, ∑ r : Cc n i, f ((splitEquiv i).symm (c, r)) := by
  rw [← Equiv.sum_comp (splitEquiv i).symm f, Fintype.sum_prod_type]

theorem piLin_lift {n : ℕ} (a : Fin n) (Φ : QMap) (X : Mat n) :
    piLin (Function.update (fun _ => (LinearMap.id : QMap)) a Φ) X =
      Matrix.reindex (splitEquiv a).symm (splitEquiv a).symm (applyFirst (⇑Φ) (splitAt a X)) := by
  ext y y'
  rw [piLin_apply]
  have hP : ∀ x x' : Fin n → Qubit,
      ∏ j, (Function.update (fun _ => (LinearMap.id : QMap)) a Φ j)
        (Matrix.single (x j) (x' j) 1) (y j) (y' j) =
      Φ (Matrix.single (x a) (x' a) 1) (y a) (y' a) *
        (if (∀ j : {j // j ≠ a}, x j = y j ∧ x' j = y' j) then 1 else 0) := by
    intro x x'
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ a]
    simp only [Function.update_self]
    congr 1
    have : ∀ j : {j // j ≠ a}, (Function.update (fun _ => (LinearMap.id : QMap)) a Φ j)
        (Matrix.single (x j) (x' j) 1) (y j) (y' j) = if x j = y j ∧ x' j = y' j then 1 else 0 := by
      intro j
      rw [Function.update_of_ne j.2]
      simp [Matrix.single_apply]
    simp only [this]
    rw [Finset.prod_boole]
    simp
  simp only [hP]
  simp only [sum_split a, symm_i, symm_ne]
  set ry : Cc n a := fun j => y j.1 with hry
  set ry' : Cc n a := fun j => y' j.1 with hry'
  have hL : ∀ c : Qubit, ∑ r : Cc n a, ∑ d : Qubit, ∑ r' : Cc n a,
      X ((splitEquiv a).symm (c, r)) ((splitEquiv a).symm (d, r')) *
        (Φ (Matrix.single c d 1) (y a) (y' a) *
          if ∀ j : {j // j ≠ a}, r j = y j.1 ∧ r' j = y' j.1 then 1 else 0) =
      ∑ d : Qubit, X ((splitEquiv a).symm (c, ry)) ((splitEquiv a).symm (d, ry')) *
        Φ (Matrix.single c d 1) (y a) (y' a) := by
    intro c
    rw [Finset.sum_eq_single ry]
    · refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_eq_single ry']
      · rw [if_pos (fun j => ⟨rfl, rfl⟩)]
        ring
      · intro b _ hb
        rw [if_neg, mul_zero, mul_zero]
        intro h
        exact hb (funext fun j => (h j).2)
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro b _ hb
      apply Finset.sum_eq_zero
      intro d _
      apply Finset.sum_eq_zero
      intro r' _
      rw [if_neg, mul_zero, mul_zero]
      intro h
      exact hb (funext fun j => (h j).1)
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [hL]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, applyFirst, Matrix.of_apply, splitAt,
    split_fst]
  rw [linear_expand' Φ]
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_symm, Matrix.of_apply]
  congr 3 <;> (funext j; rw [split_snd])

theorem lift_cp {n : ℕ} (a : Fin n) (Φ : QMap) (hΦ : IsCompletelyPositive Φ) :
    IsCompletelyPositive (piLin (Function.update (fun _ => (LinearMap.id : QMap)) a Φ)) := by
  intro r X hX
  have h := cp_ref Φ hΦ (X.submatrix
    (fun p : (Fin r × Cc n a) × Qubit => (p.1.1, (splitEquiv a).symm (p.2, p.1.2)))
    (fun p : (Fin r × Cc n a) × Qubit => (p.1.1, (splitEquiv a).symm (p.2, p.1.2))))
    (hX.submatrix _)
  have h2 := h.submatrix (fun p : Fin r × (Fin n → Qubit) => ((p.1, (splitEquiv a p.2).2), (splitEquiv a p.2).1))
  convert h2 using 1
  ext p q
  simp [idTensorSuperop, piLin_lift, applyFirst, splitAt]

theorem piLin_cp {n : ℕ} (A : Fin n → QMap) (hA : ∀ j, IsCompletelyPositive (A j)) :
    IsCompletelyPositive (piLin A) := by
  have key : ∀ S : Finset (Fin n),
      IsCompletelyPositive (piLin (fun j => if j ∈ S then A j else (LinearMap.id : QMap))) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      have : (fun j => if j ∈ (∅ : Finset (Fin n)) then A j else (LinearMap.id : QMap)) =
          fun _ => (LinearMap.id : QMap) := by
        funext j; simp
      rw [this, piLin_id]
      exact cp_id
    | insert a S ha ih =>
      have : (fun j => if j ∈ insert a S then A j else (LinearMap.id : QMap)) =
          fun j => (Function.update (fun _ => (LinearMap.id : QMap)) a (A a)) j ∘ₗ
            (if j ∈ S then A j else (LinearMap.id : QMap)) := by
        funext j
        by_cases h : j = a
        · subst h
          simp [ha]
        · simp [Function.update_of_ne h, h]
      rw [this, ← piLin_comp]
      exact cp_comp _ _ (lift_cp a (A a) (hA a)) ih
  have := key Finset.univ
  simpa using this

theorem pullback_trace {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ]
    (F : Matrix ι ι ℂ →ₗ[ℂ] Matrix κ κ ℂ) (M : Matrix κ κ ℂ) (Z : Matrix ι ι ℂ) :
    (pullback (⇑F) M * Z).trace = (M * F Z).trace := by
  conv_rhs => rw [Matrix.matrix_eq_sum_single Z]
  simp only [map_sum, Matrix.mul_sum, Matrix.trace_sum]
  have h1 : (pullback (⇑F) M * Z).trace = ∑ a, ∑ b, (M * F (Matrix.single b a 1)).trace * Z b a := by
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pullback, Matrix.of_apply]
  rw [h1, Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  have : Matrix.single b a (Z b a) = Z b a • Matrix.single b a (1 : ℂ) := by
    ext p q; simp [Matrix.single_apply]
  rw [this, map_smul, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul, mul_comm]

end PartA

theorem chan_pos {a b : Type} [Fintype a] [Fintype b] (L : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hL : IsQuantumChannel L) (X : Matrix a a ℂ) (hX : X.PosSemidef) : (L X).PosSemidef := by
  have h1 := hL.1 1 (X.submatrix (fun p : Fin 1 × a => p.2) (fun p : Fin 1 × a => p.2))
    (hX.submatrix _)
  have h2 := h1.submatrix (fun j : b => ((0 : Fin 1), j))
  convert h2 using 1
  ext p q
  rfl


theorem spec {n : Type} [Fintype n] [DecidableEq n] (H : Matrix n n ℂ) (hH : H.IsHermitian) :
    ∃ U : Matrix n n ℂ, Uᴴ * U = 1 ∧ U * Uᴴ = 1 ∧
      H = U * Matrix.diagonal (fun i => ((hH.eigenvalues i : ℝ) : ℂ)) * Uᴴ := by
  refine ⟨(hH.eigenvectorUnitary : Matrix n n ℂ), ?_, ?_, ?_⟩
  · exact Unitary.coe_star_mul_self hH.eigenvectorUnitary
  · exact Unitary.coe_mul_star_self hH.eigenvectorUnitary
  · have := hH.spectral_theorem
    rw [Unitary.conjStarAlgAut_apply] at this
    rw [Matrix.star_eq_conjTranspose] at this
    exact this

theorem factor {n : Type} [Fintype n] [DecidableEq n] (σ : Matrix n n ℂ) (h : σ.PosSemidef) :
    ∃ B : Matrix n n ℂ, σ = Bᴴ * B := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec σ h.isHermitian
  set D : Matrix n n ℂ := Matrix.diagonal (fun i => ((Real.sqrt (h.isHermitian.eigenvalues i) : ℝ) : ℂ)) with hDdef
  have hD : Dᴴ * D = Matrix.diagonal (fun i => ((h.isHermitian.eigenvalues i : ℝ) : ℂ)) := by
    rw [hDdef, Matrix.diagonal_conjTranspose, Matrix.diagonal_mul_diagonal]
    congr 1
    ext i : 1
    simp only [Pi.star_apply, Complex.star_def, Complex.conj_ofReal]
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (h.eigenvalues_nonneg i)]
  refine ⟨D * Uᴴ, ?_⟩
  calc σ = U * (Dᴴ * D) * Uᴴ := by rw [hD, ← hs]
    _ = (D * Uᴴ)ᴴ * (D * Uᴴ) := by simp [Matrix.mul_assoc]

theorem trace_mul_re_nonneg {n : Type} [Fintype n] [DecidableEq n] (M Y : Matrix n n ℂ)
    (hM : M.PosSemidef) (hY : Y.PosSemidef) : 0 ≤ (M * Y).trace.re := by
  obtain ⟨C, hC⟩ := factor Y hY
  have h1 : (M * Y).trace = (C * M * Cᴴ).trace := by
    rw [hC, Matrix.trace_mul_comm, Matrix.mul_assoc, Matrix.mul_assoc]
    rw [Matrix.trace_mul_comm]; simp only [Matrix.mul_assoc]
  rw [h1]
  exact (Complex.nonneg_iff.mp (hM.mul_mul_conjTranspose_same C).trace_nonneg).1

theorem effectProb_nonneg {ι : Type} [Fintype ι] [DecidableEq ι] (M Y : Matrix ι ι ℂ)
    (hM : IsEffect M) (hY : Y.PosSemidef) : 0 ≤ effectProb M Y :=
  trace_mul_re_nonneg M Y hM.1 hY

theorem effectProb_le_one {ι : Type} [Fintype ι] [DecidableEq ι] (M Y : Matrix ι ι ℂ)
    (hM : IsEffect M) (hY : IsDensityMatrix Y) : effectProb M Y ≤ 1 := by
  have h := trace_mul_re_nonneg (1 - M) Y hM.2 hY.1
  have h2 : ((1 - M) * Y).trace = Y.trace - (M * Y).trace := by
    rw [Matrix.sub_mul, Matrix.one_mul, Matrix.trace_sub]
  rw [h2, hY.2] at h
  simp only [Complex.sub_re, Complex.one_re] at h
  unfold effectProb
  linarith


def liftEff {n : ℕ} (i : Fin n) (P : Matrix Qubit Qubit ℂ) :
    Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ :=
  Matrix.of fun y y' => P (y i) (y' i) * (open Classical in if ∀ j, j ≠ i → y j = y' j then 1 else 0)

/-- The basis vector `|0…0⟩` with `a` at register `i`. -/
def uvec (n : ℕ) (i : Fin n) (a : Qubit) : Fin n → Qubit := Function.update (fun _ => (0 : Qubit)) i a

/-- Embed a single-register operator as `ρ ⊗ |0…0⟩⟨0…0|`. -/
def embed {n : ℕ} (i : Fin n) (ρ : Matrix Qubit Qubit ℂ) :
    Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ :=
  Matrix.of fun x x' => ∑ a, ∑ b, (if x = uvec n i a then (1 : ℂ) else 0) * ρ a b *
    (if x' = uvec n i b then (1 : ℂ) else 0)

def embedE (n : ℕ) (i : Fin n) : Matrix Qubit (Fin n → Qubit) ℂ :=
  Matrix.of fun a y => if y = uvec n i a then (1 : ℂ) else 0

theorem uvec_inj {n : ℕ} (i : Fin n) {a b : Qubit} (h : uvec n i a = uvec n i b) : a = b := by
  have := congrFun h i
  simpa [uvec] using this

theorem embedE_mul {n : ℕ} (i : Fin n) : embedE n i * (embedE n i)ᴴ = 1 := by
  ext a b
  simp only [Matrix.mul_apply, embedE, Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    apply Finset.sum_eq_zero
    intro y _
    by_cases h1 : y = uvec n i a
    · have : y ≠ uvec n i b := fun h2 => h (uvec_inj i (h1.symm.trans h2))
      simp [this]
    · simp [h1]

theorem embed_eq {n : ℕ} (i : Fin n) (ρ : Matrix Qubit Qubit ℂ) :
    embed i ρ = (embedE n i)ᴴ * ρ * embedE n i := by
  ext x x'
  simp only [embed, embedE, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.of_apply]
  simp only [apply_ite (star : ℂ → ℂ), star_one, star_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.sum_mul]

theorem embed_dens {n : ℕ} (i : Fin n) (ρ : Matrix Qubit Qubit ℂ) (h : IsDensityMatrix ρ) :
    IsDensityMatrix (embed i ρ) := by
  rw [embed_eq]
  refine ⟨h.1.conjTranspose_mul_mul_same _, ?_⟩
  rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, embedE_mul, Matrix.one_mul]
  exact h.2

theorem sum_embed {n : ℕ} (i : Fin n) (ρ : Matrix Qubit Qubit ℂ)
    (f : (Fin n → Qubit) → (Fin n → Qubit) → ℂ) :
    ∑ x, ∑ x', embed i ρ x x' * f x x' = ∑ a, ∑ b, ρ a b * f (uvec n i a) (uvec n i b) := by
  simp only [embed, Matrix.of_apply, Finset.sum_mul]
  calc _ = ∑ x, ∑ a, ∑ b, ∑ x', (if x = uvec n i a then (1 : ℂ) else 0) * ρ a b *
          (if x' = uvec n i b then (1 : ℂ) else 0) * f x x' :=
        Finset.sum_congr rfl fun x _ => by
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = ∑ a, ∑ x, ∑ b, ∑ x', (if x = uvec n i a then (1 : ℂ) else 0) * ρ a b *
          (if x' = uvec n i b then (1 : ℂ) else 0) * f x x' := Finset.sum_comm
    _ = ∑ a, ∑ b, ∑ x, ∑ x', (if x = uvec n i a then (1 : ℂ) else 0) * ρ a b *
          (if x' = uvec n i b then (1 : ℂ) else 0) * f x x' :=
        Finset.sum_congr rfl fun a _ => Finset.sum_comm
    _ = _ := by
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        simp

theorem symm_i {n : ℕ} (i : Fin n) (a1 : Qubit) (r : {j : Fin n // j ≠ i} → Qubit) :
    (splitEquiv i).symm (a1, r) i = a1 := by
  simp [splitEquiv, Equiv.piSplitAt]

theorem symm_ne {n : ℕ} (i : Fin n) (a1 : Qubit) (r : {j : Fin n // j ≠ i} → Qubit)
    (j : {j : Fin n // j ≠ i}) : (splitEquiv i).symm (a1, r) j.1 = r j := by
  simp [splitEquiv, Equiv.piSplitAt, j.2]

theorem linear_expand (F : Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ) (ρ : Matrix Qubit Qubit ℂ) :
    F ρ = ∑ c, ∑ d, ρ c d • F (Matrix.single c d 1) := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single ρ]
  simp only [map_sum]
  refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => ?_
  rw [← map_smul]
  congr 1
  ext x y
  simp [Matrix.single_apply]

theorem trace_liftEff_embed (n : ℕ) (A : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hA : ∀ j, IsQuantumChannel (A j)) (i : Fin n) (P ρ : Matrix Qubit Qubit ℂ) :
    (liftEff i P * tensorChannel A (embed i ρ)).trace = (P * A i ρ).trace := by
  set g : {j : Fin n // j ≠ i} → Matrix Qubit Qubit ℂ := fun j => A j.1 (Matrix.single 0 0 1) with hg
  have hZ : ∀ y y', tensorChannel A (embed i ρ) y y' = ∑ a, ∑ b, ρ a b *
      (A i (Matrix.single a b 1) (y i) (y' i) * ∏ j : {j : Fin n // j ≠ i}, g j (y j) (y' j)) := by
    intro y y'
    unfold tensorChannel piSuperop
    simp only [Matrix.of_apply]
    rw [sum_embed]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    congr 1
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    congr 1
    · simp [uvec]
    · refine Finset.prod_congr rfl fun j _ => ?_
      simp [uvec, Function.update_of_ne j.2, hg]
  have hL : ∀ a1 b1 r r', liftEff i P ((splitEquiv i).symm (a1, r)) ((splitEquiv i).symm (b1, r')) =
      P a1 b1 * (if r = r' then 1 else 0) := by
    intro a1 b1 r r'
    simp only [liftEff, Matrix.of_apply]
    rw [symm_i, symm_i]
    congr 1
    by_cases h : r = r'
    · subst h
      rw [if_pos rfl, if_pos]
      intro j hj
      have e1 := symm_ne i a1 r ⟨j, hj⟩
      have e2 := symm_ne i b1 r ⟨j, hj⟩
      simp only at e1 e2
      rw [e1, e2]
    · rw [if_neg h, if_neg]
      intro hh
      apply h
      funext j
      have := hh j.1 j.2
      simpa [symm_ne] using this
  have h1 : ∀ f : (Fin n → Qubit) → ℂ, ∑ y, f y =
      ∑ a1, ∑ r, f ((splitEquiv i).symm (a1, r)) := fun f => by
    rw [← Equiv.sum_comp (splitEquiv i).symm f, Fintype.sum_prod_type]
  have hZ' : ∀ y y', tensorChannel A (embed i ρ) y y' =
      A i ρ (y i) (y' i) * ∏ j : {j : Fin n // j ≠ i}, g j (y j) (y' j) := by
    intro y y'
    rw [hZ, linear_expand (A i) ρ]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
    ring
  have hprod : ∑ r : {j : Fin n // j ≠ i} → Qubit, ∑ r' : {j : Fin n // j ≠ i} → Qubit,
      (if r = r' then (1 : ℂ) else 0) * ∏ j, g j (r' j) (r j) = 1 := by
    have e1 : ∀ r : {j : Fin n // j ≠ i} → Qubit, ∑ r' : {j : Fin n // j ≠ i} → Qubit,
        (if r = r' then (1 : ℂ) else 0) * ∏ j, g j (r' j) (r j) = ∏ j, g j (r j) (r j) := by
      intro r
      simp
    simp only [e1]
    have e2 := Finset.prod_univ_sum (fun _ : {j : Fin n // j ≠ i} => (Finset.univ : Finset Qubit))
      (fun j q => g j q q)
    rw [Fintype.piFinset_univ] at e2
    rw [← e2]
    refine Finset.prod_eq_one fun j _ => ?_
    have := (hA j.1).2 (Matrix.single (0 : Qubit) 0 1)
    simpa [Matrix.trace, hg] using this
  have key : ∀ a1 b1 : Qubit, ∑ r : {j : Fin n // j ≠ i} → Qubit, ∑ r' : {j : Fin n // j ≠ i} → Qubit,
      (P a1 b1 * (if r = r' then (1 : ℂ) else 0)) * (A i ρ b1 a1 * ∏ j, g j (r' j) (r j)) =
        P a1 b1 * A i ρ b1 a1 := by
    intro a1 b1
    have : ∑ r : {j : Fin n // j ≠ i} → Qubit, ∑ r' : {j : Fin n // j ≠ i} → Qubit,
      (P a1 b1 * (if r = r' then (1 : ℂ) else 0)) * (A i ρ b1 a1 * ∏ j, g j (r' j) (r j)) =
        (P a1 b1 * A i ρ b1 a1) * ∑ r : {j : Fin n // j ≠ i} → Qubit, ∑ r' : {j : Fin n // j ≠ i} → Qubit,
      (if r = r' then (1 : ℂ) else 0) * ∏ j, g j (r' j) (r j) := by
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun r' _ => ?_
      ring
    rw [this, hprod, mul_one]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  simp only [h1, hL, hZ', symm_i, symm_ne]
  calc _ = ∑ a1 : Qubit, ∑ b1 : Qubit, ∑ r : {j : Fin n // j ≠ i} → Qubit,
        ∑ r' : {j : Fin n // j ≠ i} → Qubit,
        (P a1 b1 * (if r = r' then (1 : ℂ) else 0)) * (A i ρ b1 a1 * ∏ j, g j (r' j) (r j)) := by
        refine Finset.sum_congr rfl fun a1 _ => Finset.sum_comm
    _ = _ := by
        simp only [key]

section comp
def pureM {ι : Type} (ψ : ι → ℂ) : Matrix ι ι ℂ := Matrix.vecMulVec ψ (star ψ)

theorem pureM_apply {ι : Type} (ψ : ι → ℂ) (a b : ι) : pureM ψ a b = ψ a * star (ψ b) := rfl

theorem decomp {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : IsDensityMatrix X) :
    ∃ (d : ι → ℝ) (u : ι → ι → ℂ), (∀ k, 0 ≤ d k) ∧ ∑ k, d k = 1 ∧
      (∀ k, ∑ a, star (u k a) * u k a = 1) ∧ X = ∑ k, (d k : ℂ) • pureM (u k) := by
  obtain ⟨U, hU1, hU2, hs⟩ := spec X hX.1.isHermitian
  refine ⟨fun k => hX.1.isHermitian.eigenvalues k, fun k a => U a k,
    fun k => hX.1.eigenvalues_nonneg k, ?_, ?_, ?_⟩
  · have h := hX.1.isHermitian.trace_eq_sum_eigenvalues
    have h2 := (hX.2.symm.trans h).symm
    exact Complex.ofReal_injective (by simpa using h2)
  · intro k
    have h1 := congr_fun (congr_fun hU1 k) k
    simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using h1
  · ext a b
    conv_lhs => rw [hs]
    simp [Matrix.mul_apply, Matrix.diagonal, Matrix.conjTranspose_apply, Finset.sum_ite_eq,
      pureM_apply, Matrix.sum_apply, mul_comm, mul_left_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    ring

theorem unit_le {ι : Type} [Fintype ι] (u : ι → ℂ) (hu : ∑ a, star (u a) * u a = 1) (a : ι) :
    ‖u a‖ ≤ 1 := by
  have h1 : ∑ a, ‖u a‖ ^ 2 = 1 := by
    have := congrArg Complex.re hu
    simp only [Complex.re_sum, Complex.star_def, Complex.conj_mul', Complex.one_re, ← Complex.ofReal_pow,
      Complex.ofReal_re] at this
    exact this
  have h2 : ‖u a‖ ^ 2 ≤ 1 := by
    rw [← h1]
    exact Finset.single_le_sum (f := fun a => ‖u a‖ ^ 2) (fun j _ => by positivity) (Finset.mem_univ a)
  nlinarith [norm_nonneg (u a)]

theorem entry_le {ι : Type} [Fintype ι] [DecidableEq ι] (X : Matrix ι ι ℂ) (hX : IsDensityMatrix X)
    (a b : ι) : ‖X a b‖ ≤ 1 := by
  obtain ⟨d, u, hd0, hd1, hu, hXe⟩ := decomp X hX
  have : X a b = ∑ k, (d k : ℂ) * (u k a * star (u k b)) := by
    conv_lhs => rw [hXe]
    simp [Matrix.sum_apply, pureM_apply]
  rw [this]
  calc ‖∑ k, (d k : ℂ) * (u k a * star (u k b))‖ ≤ ∑ k, ‖(d k : ℂ) * (u k a * star (u k b))‖ :=
        norm_sum_le _ _
    _ ≤ ∑ k, d k := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_of_nonneg (hd0 k)]
        have h1 := unit_le (u k) (hu k) a
        have h2 := unit_le (u k) (hu k) b
        have h3 : ‖u k a‖ * ‖u k b‖ ≤ 1 := by nlinarith [norm_nonneg (u k a), norm_nonneg (u k b)]
        nlinarith [hd0 k]
    _ = 1 := hd1
end comp
end GuanQinQDP.Dev.Transport
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.Transport
open GuanQinQDP.Restricted
open GuanQinQDP.Restricted.Supplement
open BaconThesis.ExchangeUniv
open scoped Matrix ComplexOrder Pointwise

theorem exists_density : ∃ ρ : Matrix Qubit Qubit ℂ, IsDensityMatrix ρ := by
  refine ⟨Matrix.diagonal (fun p => if p = 0 then 1 else 0), ?_, ?_⟩
  · refine Matrix.PosSemidef.diagonal ?_
    intro p
    show (0 : ℂ) ≤ (if p = 0 then 1 else 0)
    split_ifs <;> simp
  · simp [Matrix.trace, Matrix.diag_diagonal, Fin.sum_univ_two]

/-- The replacement channel `X ↦ Tr(X) σ`. -/
noncomputable def replChan {a : Type} [Fintype a] (σ : Matrix a a ℂ) :
    Matrix a a ℂ →ₗ[ℂ] Matrix a a ℂ :=
  (Matrix.traceLinearMap a ℂ ℂ).smulRight σ

theorem replChan_apply {a : Type} [Fintype a] (σ X : Matrix a a ℂ) :
    replChan σ X = X.trace • σ := rfl

theorem replChan_isChannel {a : Type} [Fintype a] (σ : Matrix a a ℂ) (hσ : IsDensityMatrix σ) :
    IsQuantumChannel (replChan σ) := by
  refine ⟨?_, ?_⟩
  · intro m X hX
    have hc : (Matrix.of fun r r' : Fin m => ∑ i, X (r, i) (r', i)).PosSemidef := by
      have : (Matrix.of fun r r' : Fin m => ∑ i, X (r, i) (r', i)) =
          ∑ i, X.submatrix (fun r => (r, i)) (fun r => (r, i)) := by
        ext r r'; simp [Matrix.sum_apply]
      rw [this]
      exact Matrix.posSemidef_sum _ (fun i _ => hX.submatrix _)
    have := hc.kronecker hσ.1
    have h2 : idTensorSuperop (replChan σ) X = Matrix.kroneckerMap (fun x1 x2 => x1 * x2)
        (Matrix.of fun r r' : Fin m => ∑ i, X (r, i) (r', i)) σ := by
      ext p q
      simp [idTensorSuperop, replChan, Matrix.kroneckerMap_apply, Matrix.trace]
    rw [h2]
    exact this
  · intro X
    simp [replChan, hσ.2]

theorem splitAt_apply {n : ℕ} (i : Fin n) (X : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ) (c d : Qubit)
    (r r' : {j : Fin n // j ≠ i} → Qubit) :
    splitAt i X (c, r) (d, r') = X ((splitEquiv i).symm (c, r)) ((splitEquiv i).symm (d, r')) := by
  simp [splitAt, Matrix.reindex_apply, Matrix.submatrix_apply]

theorem uvec_eq {n : ℕ} (i : Fin n) (a : Qubit) :
    uvec n i a = (splitEquiv i).symm (a, fun _ => 0) := by
  funext j
  by_cases hj : j = i
  · subst hj; simp [uvec, symm_i]
  · have := symm_ne i a (fun _ => 0) ⟨j, hj⟩
    simp only at this
    rw [this]
    simp [uvec, Function.update_of_ne hj]

theorem embed_symm {n : ℕ} (i : Fin n) (ρ : Matrix Qubit Qubit ℂ) (c d : Qubit)
    (r r' : {j : Fin n // j ≠ i} → Qubit) :
    embed i ρ ((splitEquiv i).symm (c, r)) ((splitEquiv i).symm (d, r')) =
      if r = (fun _ => 0) ∧ r' = (fun _ => 0) then ρ c d else 0 := by
  simp only [embed, Matrix.of_apply, uvec_eq, EmbeddingLike.apply_eq_iff_eq, Prod.mk.injEq]
  by_cases hr : r = (fun _ => 0) <;> by_cases hr' : r' = (fun _ => 0) <;> simp [hr, hr']

noncomputable def kraus {I κ : Type} [Fintype I] [Fintype κ] (K : κ → Matrix I I ℂ) :
    Matrix I I ℂ →ₗ[ℂ] Matrix I I ℂ :=
  ∑ k, (LinearMap.mulLeft ℂ (K k)) ∘ₗ (LinearMap.mulRight ℂ (K k)ᴴ)

theorem kraus_apply {I κ : Type} [Fintype I] [Fintype κ] (K : κ → Matrix I I ℂ)
    (X : Matrix I I ℂ) : kraus K X = ∑ k, K k * X * (K k)ᴴ := by
  simp [kraus, LinearMap.sum_apply, Matrix.mul_assoc]

theorem kraus_trace {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] (K : κ → Matrix I I ℂ)
    (hK : ∑ k, (K k)ᴴ * K k = 1) (X : Matrix I I ℂ) : (kraus K X).trace = X.trace := by
  rw [kraus_apply, Matrix.trace_sum]
  have : ∀ k, (K k * X * (K k)ᴴ).trace = ((K k)ᴴ * K k * X).trace := by
    intro k
    rw [Matrix.trace_mul_comm (K k * X), Matrix.mul_assoc]
  simp only [this]
  rw [← Matrix.trace_sum, ← Finset.sum_mul, hK, Matrix.one_mul]

theorem kraus_idTensor {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] (K : κ → Matrix I I ℂ)
    (r : ℕ) (X : Matrix (Fin r × I) (Fin r × I) ℂ) :
    idTensorSuperop (⇑(kraus K)) X =
      ∑ k, Matrix.kronecker (1 : Matrix (Fin r) (Fin r) ℂ) (K k) * X *
        (Matrix.kronecker (1 : Matrix (Fin r) (Fin r) ℂ) (K k))ᴴ := by
  ext ⟨a, i⟩ ⟨b, j⟩
  simp only [idTensorSuperop, Matrix.of_apply, kraus_apply, Matrix.sum_apply, Matrix.mul_apply,
    Matrix.conjTranspose_apply, Fintype.sum_prod_type]
  simp [Matrix.kronecker, Matrix.kroneckerMap_apply, Matrix.one_apply, Finset.sum_ite_eq, ite_mul]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp only [apply_ite (starRingEnd ℂ), map_zero, mul_ite, mul_zero]
  conv_rhs => rw [Finset.sum_comm]
  simp [Finset.sum_ite_eq]

theorem kraus_cp {I κ : Type} [Fintype I] [DecidableEq I] [Fintype κ] (K : κ → Matrix I I ℂ) :
    QAlgorithms.Entanglement.IsCompletelyPositive (kraus K) := by
  intro r X hX
  rw [kraus_idTensor]
  exact Matrix.posSemidef_sum _ fun k _ => hX.mul_mul_conjTranspose_same _

theorem pauli_expand (M : Matrix (Fin 2) (Fin 2) ℂ) (h : M 0 0 + M 1 1 = 0) :
    M = ∑ a : Fin 3, ((1 / 2 : ℂ) * (pauli a * M).trace) • pauli a := by
  have h' : M 1 1 = -M 0 0 := by linear_combination h
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, h'] <;> ring_nf <;> simp [Complex.I_sq] <;> ring

theorem pauli_trace (a : Fin 3) : (pauli a).trace = 0 := by
  fin_cases a <;> simp [pauli, Matrix.trace, Fin.sum_univ_succ]


/-! ### Section 2: channel facts -/

theorem E_psd (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hCP : IsCompletelyPositive E) (X : Matrix (Fin 2) (Fin 2) ℂ) (hX : X.PosSemidef) :
    (E X).PosSemidef := by
  have h := hCP 1 (X.submatrix Prod.snd Prod.snd) (hX.submatrix _)
  have h2 := h.submatrix (fun i => ((0 : Fin 1), i))
  convert h2 using 1
  ext i j
  rfl

theorem one_add_pauli_psd (a : Fin 3) :
    (1 + pauli a : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
  have h0 : (1 + pauli 0 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    have : (1 + pauli 0 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; 1, 0] * (!![1, 0; 1, 0])ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have h1 : (1 + pauli 1 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    have : (1 + pauli 1 : Matrix (Fin 2) (Fin 2) ℂ) =
        !![1, 0; Complex.I, 0] * (!![1, 0; Complex.I, 0])ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
  have h2 : (1 + pauli 2 : Matrix (Fin 2) (Fin 2) ℂ).PosSemidef := by
    have : (1 + pauli 2 : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 1; 0, 0] * (!![1, 1; 0, 0])ᴴ := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [pauli, Matrix.mul_apply, Fin.sum_univ_succ]
    rw [this]; exact Matrix.posSemidef_self_mul_conjTranspose _
  fin_cases a
  exacts [h0, h1, h2]

theorem E_herm (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hE : IsQuantumChannel E) (a : Fin 3) : (E (pauli a)).IsHermitian := by
  have h1 := (E_psd E hE.1 _ (Matrix.PosSemidef.one (n := Fin 2) (R := ℂ))).isHermitian
  have h2 := (E_psd E hE.1 _ (one_add_pauli_psd a)).isHermitian
  have : E (pauli a) = E (1 + pauli a) - E 1 := by rw [map_add]; abel
  rw [this]; exact h2.sub h1

theorem coeff_real (M : Matrix (Fin 2) (Fin 2) ℂ) (hM : M.IsHermitian) (b : Fin 3) :
    ((1 / 2 : ℂ) * (pauli b * M).trace) = (((1 / 2 : ℝ) * (pauli b * M).trace.re : ℝ) : ℂ) := by
  have h00 := hM.apply 0 0
  have h11 := hM.apply 1 1
  have h01 := hM.apply 0 1
  have h10 := hM.apply 1 0
  simp only [Complex.star_def, Complex.ext_iff, Complex.conj_re, Complex.conj_im] at h00 h11 h01 h10
  apply Complex.ext
  · fin_cases b <;> simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ]
  · fin_cases b <;> simp [pauli, Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.vecMul, dotProduct] <;> linarith

theorem E_expand (E : Matrix (Fin 2) (Fin 2) ℂ →ₗ[ℂ] Matrix (Fin 2) (Fin 2) ℂ)
    (hE : IsQuantumChannel E) (a : Fin 3) :
    E (pauli a) = ∑ b : Fin 3, ((blochMatrix ⇑E b a : ℝ) : ℂ) • pauli b := by
  have htr : E (pauli a) 0 0 + E (pauli a) 1 1 = 0 := by
    have := hE.2 (pauli a)
    rw [pauli_trace] at this
    simpa [Matrix.trace, Fin.sum_univ_two] using this
  conv_lhs => rw [pauli_expand _ htr]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [coeff_real _ (E_herm E hE a) b]
  rfl



end GuanQinQDP.Dev.Transport
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.Transport
open GuanQinQDP.Restricted
open GuanQinQDP.Restricted.Supplement
open BaconThesis.ExchangeUniv
open PartA
open scoped Matrix ComplexOrder Pointwise

/-- The single-register lift `Ψ ⊗ id`, on all of `Mat n`. -/
noncomputable def Lft {n : ℕ} (i : Fin n) (Ψ : QMap) : Mat n →ₗ[ℂ] Mat n :=
  piLin (Function.update (fun _ => (LinearMap.id : QMap)) i Ψ)

theorem idChan : IsQuantumChannel (LinearMap.id : QMap) := ⟨cp_id, fun _ => rfl⟩

theorem piLin_chan {n : ℕ} (A : Fin n → QMap) (hA : ∀ j, IsQuantumChannel (A j)) :
    IsQuantumChannel (piLin A) :=
  ⟨piLin_cp A fun j => (hA j).1, fun X => piLin_trace A (fun j => (hA j).2) X⟩

theorem update_chan {n : ℕ} (A : Fin n → QMap) (hA : ∀ j, IsQuantumChannel (A j)) (i : Fin n)
    (Ψ : QMap) (hΨ : IsQuantumChannel Ψ) : ∀ j, IsQuantumChannel (Function.update A i Ψ j) := by
  intro j
  by_cases h : j = i
  · subst h; simpa using hΨ
  · rw [Function.update_of_ne h]; exact hA j

theorem lft_chan {n : ℕ} (i : Fin n) (Ψ : QMap) (hΨ : IsQuantumChannel Ψ) :
    IsQuantumChannel (Lft i Ψ) :=
  piLin_chan _ (update_chan _ (fun _ => idChan) i Ψ hΨ)

theorem splitAt_inj {n : ℕ} (i : Fin n) {X Y : Mat n} (h : splitAt i X = splitAt i Y) : X = Y := by
  have := congrArg (Matrix.reindex (splitEquiv i).symm (splitEquiv i).symm) h
  simpa [splitAt] using this

theorem lft_split {n : ℕ} (i : Fin n) (Ψ : QMap) (X : Mat n) :
    splitAt i (Lft i Ψ X) = applyFirst (⇑Ψ) (splitAt i X) := by
  unfold Lft
  rw [piLin_lift]
  simp [splitAt]

theorem lft_comp {n : ℕ} (i : Fin n) (Ψ Ψ' : QMap) (X : Mat n) :
    Lft i Ψ (Lft i Ψ' X) = Lft i (Ψ ∘ₗ Ψ') X := by
  have h := piLin_comp (Function.update (fun _ => (LinearMap.id : QMap)) i Ψ)
    (Function.update (fun _ => (LinearMap.id : QMap)) i Ψ')
  have e : (fun j => (Function.update (fun _ => (LinearMap.id : QMap)) i Ψ) j ∘ₗ
      (Function.update (fun _ => (LinearMap.id : QMap)) i Ψ') j) =
      Function.update (fun _ => (LinearMap.id : QMap)) i (Ψ ∘ₗ Ψ') := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [e] at h
  exact (LinearMap.congr_fun h X)

/-- The map with the register `i` left untouched. -/
noncomputable def Tid {n : ℕ} (E : Fin n → QMap) (i : Fin n) : Mat n →ₗ[ℂ] Mat n :=
  piLin (Function.update E i LinearMap.id)

theorem tid_chan {n : ℕ} (E : Fin n → QMap) (hE : ∀ j, IsQuantumChannel (E j)) (i : Fin n) :
    IsQuantumChannel (Tid E i) :=
  piLin_chan _ (update_chan _ hE i _ idChan)

theorem tensor_split {n : ℕ} (E : Fin n → QMap) (i : Fin n) (X : Mat n) :
    piLin E X = Lft i (E i) (Tid E i X) := by
  have h := piLin_comp (Function.update (fun _ => (LinearMap.id : QMap)) i (E i))
    (Function.update E i LinearMap.id)
  have e : (fun j => (Function.update (fun _ => (LinearMap.id : QMap)) i (E i)) j ∘ₗ
      (Function.update E i LinearMap.id) j) = E := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [e] at h
  exact (LinearMap.congr_fun h X).symm

theorem tid_lft {n : ℕ} (E : Fin n → QMap) (i : Fin n) (Ψ : QMap) (X : Mat n) :
    Tid E i (Lft i Ψ X) = Lft i Ψ (Tid E i X) := by
  have h1 := piLin_comp (Function.update E i LinearMap.id)
    (Function.update (fun _ => (LinearMap.id : QMap)) i Ψ)
  have h2 := piLin_comp (Function.update (fun _ => (LinearMap.id : QMap)) i Ψ)
    (Function.update E i LinearMap.id)
  have e1 : (fun j => (Function.update E i LinearMap.id) j ∘ₗ
      (Function.update (fun _ => (LinearMap.id : QMap)) i Ψ) j) = Function.update E i Ψ := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  have e2 : (fun j => (Function.update (fun _ => (LinearMap.id : QMap)) i Ψ) j ∘ₗ
      (Function.update E i LinearMap.id) j) = Function.update E i Ψ := by
    funext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [Function.update_of_ne hj]
  rw [e1] at h1
  rw [e2] at h2
  have a := LinearMap.congr_fun h1 X
  have b := LinearMap.congr_fun h2 X
  simp only [LinearMap.comp_apply] at a b
  unfold Tid Lft
  exact a.trans b.symm

/-- Neighbors, unsplit. -/
theorem nb_iff {n : ℕ} (i : Fin n) (ρ σ : Mat n) :
    NeighborAt i ρ σ ↔ ∃ Φ : QMap, IsQuantumChannel Φ ∧ (σ = Lft i Φ ρ ∨ ρ = Lft i Φ σ) := by
  constructor
  · rintro ⟨Φ, hΦ, h | h⟩
    · exact ⟨Φ, hΦ, Or.inl (splitAt_inj i (by rw [lft_split]; exact h))⟩
    · exact ⟨Φ, hΦ, Or.inr (splitAt_inj i (by rw [lft_split]; exact h))⟩
  · rintro ⟨Φ, hΦ, h | h⟩
    · exact ⟨Φ, hΦ, Or.inl (by rw [← lft_split, h])⟩
    · exact ⟨Φ, hΦ, Or.inr (by rw [← lft_split, h])⟩

theorem nb_symm {n : ℕ} (i : Fin n) {ρ σ : Mat n} (h : NeighborAt i ρ σ) : NeighborAt i σ ρ := by
  obtain ⟨Φ, hΦ, h | h⟩ := (nb_iff i ρ σ).1 h
  · exact (nb_iff i σ ρ).2 ⟨Φ, hΦ, Or.inr h⟩
  · exact (nb_iff i σ ρ).2 ⟨Φ, hΦ, Or.inl h⟩

theorem nb_refl {n : ℕ} (i : Fin n) (ρ : Mat n) : NeighborAt i ρ ρ :=
  neighborFirst_refl _

/-- Trace preserving maps keep the partial trace. -/
theorem tl_applyFirst {n : ℕ} (i : Fin n) (Φ : QMap) (hΦ : ∀ X, (Φ X).trace = X.trace)
    (Y : Matrix (Qubit × Cc n i) (Qubit × Cc n i) ℂ) :
    traceLeft (applyFirst (⇑Φ) Y) = traceLeft Y := by
  ext r s
  have := hΦ (Matrix.of fun c d => Y (c, r) (d, s))
  simp only [traceLeft, applyFirst, Matrix.of_apply]
  simpa [Matrix.trace] using this

theorem tl_lft {n : ℕ} (i : Fin n) (Φ : QMap) (hΦ : ∀ X, (Φ X).trace = X.trace) (X : Mat n) :
    traceLeft (splitAt i (Lft i Φ X)) = traceLeft (splitAt i X) := by
  rw [lft_split, tl_applyFirst i Φ hΦ]

theorem nb_tl {n : ℕ} (i : Fin n) {ρ σ : Mat n} (h : NeighborAt i ρ σ) :
    traceLeft (splitAt i ρ) = traceLeft (splitAt i σ) := by
  obtain ⟨Φ, hΦ, h | h⟩ := (nb_iff i ρ σ).1 h
  · rw [h, tl_lft i Φ hΦ.2]
  · rw [h, tl_lft i Φ hΦ.2]

end GuanQinQDP.Dev.Transport
end

section
open QAlgorithms WildeQIT.EntBreaking QAlgorithms.Entanglement
namespace GuanQinQDP.Dev.Transport
open GuanQinQDP.Restricted
open GuanQinQDP.Restricted.Supplement
open BaconThesis.ExchangeUniv
open PartA
open scoped Matrix ComplexOrder Pointwise

theorem kron_entry {R : Type} [Fintype R] [DecidableEq R] (U : Matrix (Fin 2) (Fin 2) ℂ)
    (X : Matrix (Qubit × R) (Qubit × R) ℂ) (p q : Qubit) (r s : R) :
    (Matrix.kronecker U (1 : Matrix R R ℂ) * X * (Matrix.kronecker U (1 : Matrix R R ℂ))ᴴ)
      (p, r) (q, s) =
    (U * (Matrix.of fun i i' => X (i, r) (i', s)) * Uᴴ) p q := by
  simp [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply,
    Matrix.conjTranspose_apply, mul_comm, mul_left_comm, Finset.mul_sum]
  simp [apply_ite (starRingEnd ℂ), mul_ite, Finset.sum_ite_eq]

/-- The partial trace of a tensor product of maps acting on the complement registers. -/
theorem tl_tid {n : ℕ} (E : Fin n → QMap) (i : Fin n) (Y : Mat n) (r s : Cc n i) :
    traceLeft (splitAt i (Tid E i Y)) r s =
      ∑ u : Cc n i, ∑ v : Cc n i, traceLeft (splitAt i Y) u v *
        ∏ j : {j : Fin n // j ≠ i}, E j.1 (Matrix.single (u j) (v j) 1) (r j) (s j) := by
  have hP : ∀ (x x' y y' : Fin n → Qubit),
      ∏ j, (Function.update E i (LinearMap.id : QMap) j) (Matrix.single (x j) (x' j) 1) (y j) (y' j) =
        (if x i = y i ∧ x' i = y' i then 1 else 0) *
          ∏ j : {j : Fin n // j ≠ i}, E j.1 (Matrix.single (x j) (x' j) 1) (y j) (y' j) := by
    intro x x' y y'
    rw [Fintype.prod_eq_mul_prod_subtype_ne _ i]
    simp only [Function.update_self]
    refine congrArg₂ _ ?_ ?_
    · simp [Matrix.single_apply]
    · refine Finset.prod_congr rfl fun j _ => ?_
      rw [Function.update_of_ne j.2]
  have key : ∀ c c' : Qubit, ∑ a : Qubit, (if c = a ∧ c' = a then (1 : ℂ) else 0) =
      if c = c' then 1 else 0 := by
    intro c c'
    fin_cases c <;> fin_cases c' <;> simp [Fin.sum_univ_two]
  simp only [traceLeft, Matrix.of_apply, splitAt_apply, Tid, piLin_apply, hP, symm_i, symm_ne]
  have step1 : (∑ a : Qubit, ∑ x : Fin n → Qubit, ∑ x' : Fin n → Qubit,
      Y x x' * ((if x i = a ∧ x' i = a then (1 : ℂ) else 0) *
        ∏ j : {j : Fin n // j ≠ i}, E j.1 (Matrix.single (x j) (x' j) 1) (r j) (s j))) =
      ∑ x : Fin n → Qubit, ∑ x' : Fin n → Qubit, Y x x' * ((if x i = x' i then (1 : ℂ) else 0) *
        ∏ j : {j : Fin n // j ≠ i}, E j.1 (Matrix.single (x j) (x' j) 1) (r j) (s j)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x' _ => ?_
    rw [← Finset.mul_sum, ← Finset.sum_mul, key]
  rw [step1]
  simp only [sum_split i, symm_i, symm_ne]
  have e1 : ∀ (c : Qubit) (u : Cc n i), ∑ c' : Qubit, ∑ v : Cc n i,
      Y ((splitEquiv i).symm (c, u)) ((splitEquiv i).symm (c', v)) *
        ((if c = c' then (1 : ℂ) else 0) *
          ∏ j : {j : Fin n // j ≠ i}, E j.1 (Matrix.single (u j) (v j) 1) (r j) (s j)) =
      ∑ v : Cc n i, Y ((splitEquiv i).symm (c, u)) ((splitEquiv i).symm (c, v)) *
          ∏ j : {j : Fin n // j ≠ i}, E j.1 (Matrix.single (u j) (v j) 1) (r j) (s j) := by
    intro c u
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [Finset.sum_eq_single c]
    · simp
    · intro b _ hb
      simp [Ne.symm hb]
    · intro h; exact absurd (Finset.mem_univ _) h
  simp only [e1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_mul]

theorem tl_tid_eq {n : ℕ} (E : Fin n → QMap) (i : Fin n) {ρ σ : Mat n}
    (h : traceLeft (splitAt i ρ) = traceLeft (splitAt i σ)) :
    traceLeft (splitAt i (Tid E i ρ)) = traceLeft (splitAt i (Tid E i σ)) := by
  ext r s
  rw [tl_tid, tl_tid, h]

noncomputable def AdU (U : Matrix Qubit Qubit ℂ) : QMap := kraus (fun _ : Fin 1 => U)

theorem adU_apply (U X : Matrix Qubit Qubit ℂ) : AdU U X = U * X * Uᴴ := by
  simp [AdU, kraus_apply]

theorem unitary_left {U : Matrix Qubit Qubit ℂ} (hU : U ∈ Matrix.unitaryGroup Qubit ℂ) :
    Uᴴ * U = 1 := by
  have := (Matrix.mem_unitaryGroup_iff').1 hU
  simpa [Matrix.star_eq_conjTranspose] using this

theorem unitary_right {U : Matrix Qubit Qubit ℂ} (hU : U ∈ Matrix.unitaryGroup Qubit ℂ) :
    U * Uᴴ = 1 := by
  have := (Matrix.mem_unitaryGroup_iff).1 hU
  simpa [Matrix.star_eq_conjTranspose] using this

theorem adU_chan {U : Matrix Qubit Qubit ℂ} (hU : Uᴴ * U = 1) : IsQuantumChannel (AdU U) :=
  ⟨kraus_cp _, fun X => kraus_trace _ (by simpa using hU) X⟩

theorem chan_comp {a b c : Type} [Fintype a] [Fintype b] [Fintype c]
    (Φ : Matrix b b ℂ →ₗ[ℂ] Matrix c c ℂ) (Ψ : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hΦ : IsQuantumChannel Φ) (hΨ : IsQuantumChannel Ψ) : IsQuantumChannel (Φ ∘ₗ Ψ) :=
  ⟨cp_comp Φ Ψ hΦ.1 hΨ.1, fun X => by simp [hΦ.2, hΨ.2]⟩

theorem dens_chan {a b : Type} [Fintype a] [Fintype b] (L : Matrix a a ℂ →ₗ[ℂ] Matrix b b ℂ)
    (hL : IsQuantumChannel L) {X : Matrix a a ℂ} (hX : IsDensityMatrix X) :
    IsDensityMatrix (L X) :=
  ⟨chan_pos L hL X hX.1, by rw [hL.2, hX.2]⟩

theorem adU_split {n : ℕ} (i : Fin n) (U : Matrix Qubit Qubit ℂ) (Z : Mat n) :
    splitAt i (Lft i (AdU U) Z) =
      Matrix.kronecker U (1 : Matrix (Cc n i) (Cc n i) ℂ) * splitAt i Z *
        (Matrix.kronecker U (1 : Matrix (Cc n i) (Cc n i) ℂ))ᴴ := by
  rw [lft_split]
  ext ⟨p, r⟩ ⟨q, s⟩
  rw [kron_entry]
  simp [applyFirst, adU_apply]

theorem adU_inv {U : Matrix Qubit Qubit ℂ} (hU : Uᴴ * U = 1) (X : Matrix Qubit Qubit ℂ) :
    AdU Uᴴ (AdU U X) = X := by
  simp only [adU_apply, Matrix.conjTranspose_conjTranspose]
  have h2 : Uᴴ * (U * X) = X := by rw [← Matrix.mul_assoc, hU, Matrix.one_mul]
  calc Uᴴ * (U * X * Uᴴ) * U = Uᴴ * (U * X) * (Uᴴ * U) := by simp only [Matrix.mul_assoc]
    _ = X := by rw [h2, hU, Matrix.mul_one]

theorem nb_conj_aux {n : ℕ} (i : Fin n) {U : Matrix Qubit Qubit ℂ} (hU : Uᴴ * U = 1)
    (hU2 : U * Uᴴ = 1) {ρ σ : Mat n} (Φ : QMap) (hΦ : IsQuantumChannel Φ) (h : σ = Lft i Φ ρ) :
    NeighborAt i (Lft i (AdU U) ρ) (Lft i (AdU U) σ) := by
  rw [nb_iff]
  have hUh : Uᴴᴴ * Uᴴ = 1 := by simpa using hU2
  refine ⟨AdU U ∘ₗ Φ ∘ₗ AdU Uᴴ,
    chan_comp _ _ (adU_chan hU) (chan_comp _ _ hΦ (adU_chan hUh)), Or.inl ?_⟩
  have e : (AdU U ∘ₗ Φ ∘ₗ AdU Uᴴ) ∘ₗ AdU U = AdU U ∘ₗ Φ :=
    LinearMap.ext fun X => by simp [adU_inv hU]
  rw [lft_comp, h, lft_comp, e]

theorem nb_conj {n : ℕ} (i : Fin n) {U : Matrix Qubit Qubit ℂ}
    (hU : U ∈ Matrix.unitaryGroup Qubit ℂ) {ρ σ : Mat n} (h : NeighborAt i ρ σ) :
    NeighborAt i (Lft i (AdU U) ρ) (Lft i (AdU U) σ) := by
  obtain ⟨Φ, hΦ, h | h⟩ := (nb_iff i ρ σ).1 h
  · exact nb_conj_aux i (unitary_left hU) (unitary_right hU) Φ hΦ h
  · exact nb_symm i (nb_conj_aux i (unitary_left hU) (unitary_right hU) Φ hΦ h)

theorem nb_tid {n : ℕ} (E : Fin n → QMap) (i : Fin n) {ρ σ : Mat n} (h : NeighborAt i ρ σ) :
    NeighborAt i (Tid E i ρ) (Tid E i σ) := by
  obtain ⟨Φ, hΦ, h | h⟩ := (nb_iff i ρ σ).1 h
  · exact (nb_iff i _ _).2 ⟨Φ, hΦ, Or.inl (by rw [h, tid_lft])⟩
  · exact (nb_iff i _ _).2 ⟨Φ, hΦ, Or.inr (by rw [h, tid_lft])⟩

theorem splitAt_smul_sum {n m : ℕ} (i : Fin n) (c : ℂ) (d : Fin m → ℂ) (Z : Fin m → Mat n) :
    splitAt i (c • ∑ k, d k • Z k) = c • ∑ k, d k • splitAt i (Z k) := by
  ext p q
  simp [splitAt, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sum_apply]

theorem specNorm_nonneg' (Θ : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ Supplement.specNorm Θ := norm_nonneg _

theorem tl_sub_zero {n : ℕ} (i : Fin n) {A B : Mat n}
    (h : traceLeft (splitAt i A) = traceLeft (splitAt i B)) :
    traceLeft (splitAt i (A - B)) = 0 := by
  ext r s
  have := congrFun (congrFun h r) s
  simp only [traceLeft, Matrix.of_apply] at this ⊢
  simp only [splitAt, Matrix.reindex_apply, Matrix.submatrix_apply, Matrix.sub_apply] at this ⊢
  rw [Finset.sum_sub_distrib, this]
  simp

theorem move_decomp {n : ℕ} (E : Fin n → QMap) (hE : ∀ j, IsQuantumChannel (E j)) (i : Fin n)
    (R : Mat n → Mat n → Prop)
    (hRT : ∀ ρ σ, R ρ σ → R (Tid E i ρ) (Tid E i σ))
    (hRU : ∀ U ∈ Matrix.unitaryGroup Qubit ℂ, ∀ ρ σ, R ρ σ →
      R (Lft i (AdU U) ρ) (Lft i (AdU U) σ))
    (hRtl : ∀ ρ σ, R ρ σ → traceLeft (splitAt i ρ) = traceLeft (splitAt i σ))
    (ρ σ : Mat n) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (h : R ρ σ) :
    ∃ (m : ℕ) (p ε : Fin m → ℝ) (ρ' σ' : Fin m → Mat n), (∀ k, 0 ≤ p k) ∧ ∑ k, p k = 1 ∧
      (∀ k, ε k = 1 ∨ ε k = -1) ∧
      (∀ k, IsDensityMatrix (ρ' k) ∧ IsDensityMatrix (σ' k) ∧ R (ρ' k) (σ' k)) ∧
      piLin E (ρ - σ) = ((Supplement.specNorm (blochMatrix ⇑(E i)) : ℝ) : ℂ) •
        ∑ k, ((p k * ε k : ℝ) : ℂ) • (ρ' k - σ' k) := by
  have hρ' := dens_chan _ (tid_chan E hE i) hρ
  have hσ' := dens_chan _ (tid_chan E hE i) hσ
  have hY : (Tid E i ρ - Tid E i σ).IsHermitian := hρ'.1.isHermitian.sub hσ'.1.isHermitian
  have hYs : (splitAt i (Tid E i ρ - Tid E i σ)).IsHermitian := hY.submatrix _
  have hYt : traceLeft (splitAt i (Tid E i ρ - Tid E i σ)) = 0 :=
    tl_sub_zero i (hRtl _ _ (hRT ρ σ h))
  have hsplit : piLin E (ρ - σ) = Lft i (E i) (Tid E i ρ - Tid E i σ) := by
    rw [tensor_split E i, map_sub]
  obtain ⟨hpos, hzero⟩ := signed_unitary_decomposition (E i) (hE i)
  rcases lt_or_eq_of_le (specNorm_nonneg' (blochMatrix ⇑(E i))) with hlt | heq
  · obtain ⟨m, hm, p, ε, U, hp, hsum, hε, hU, hmain⟩ := hpos hlt
    refine ⟨m, p, ε, fun k => Lft i (AdU (U k)) (Tid E i ρ), fun k => Lft i (AdU (U k)) (Tid E i σ),
      hp, hsum, hε, fun k => ?_, ?_⟩
    · have hc := adU_chan (unitary_left (hU k))
      exact ⟨dens_chan _ (lft_chan i _ hc) hρ', dens_chan _ (lft_chan i _ hc) hσ',
        hRU _ (hU k) _ _ (hRT ρ σ h)⟩
    · rw [hsplit]
      apply splitAt_inj i
      rw [lft_split, hmain (Cc n i) _ hYs hYt, splitAt_smul_sum]
      simp only [splitAt_smul_sum]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      congr 1
      rw [← map_sub (Lft i (AdU (U k))), adU_split]
  · refine ⟨1, fun _ => 1, fun _ => 1, fun _ => ρ, fun _ => σ, fun _ => zero_le_one, by simp,
      fun _ => Or.inl rfl, fun _ => ⟨hρ, hσ, h⟩, ?_⟩
    rw [hsplit]
    apply splitAt_inj i
    rw [lft_split, hzero heq.symm (Cc n i) _ hYs hYt, ← heq]
    ext p q
    simp [splitAt]

/-- The value set of `κ` / `λ`. -/
def Sset {n : ℕ} (R : Mat n → Mat n → Prop) (H : Mat n) : Set ℝ :=
  {x | ∃ ρ σ : Mat n, IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ R ρ σ ∧
    x = (H * (ρ - σ)).trace.re}

theorem tr_bound {ι : Type} [Fintype ι] [DecidableEq ι] (H ρ : Matrix ι ι ℂ)
    (hρ : IsDensityMatrix ρ) : ‖(H * ρ).trace‖ ≤ ∑ a, ∑ b, ‖H a b‖ := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun a _ => ?_)
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun b _ => ?_)
  rw [norm_mul]
  have := entry_le ρ hρ b a
  nlinarith [norm_nonneg (H a b), norm_nonneg (ρ b a)]

theorem Sset_bdd {n : ℕ} (R : Mat n → Mat n → Prop) (H : Mat n) : BddAbove (Sset R H) := by
  refine ⟨2 * ∑ a, ∑ b, ‖H a b‖, ?_⟩
  rintro x ⟨ρ, σ, hρ, hσ, -, rfl⟩
  have h1 := tr_bound H ρ hρ
  have h2 := tr_bound H σ hσ
  have e : (H * (ρ - σ)).trace.re = (H * ρ).trace.re - (H * σ).trace.re := by
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
  rw [e]
  have a1 := Complex.re_le_norm (H * ρ).trace
  have a2 := Complex.abs_re_le_norm (H * σ).trace
  have a3 := neg_abs_le (H * σ).trace.re
  linarith

theorem exists_dens (n : ℕ) (i : Fin n) : ∃ ρ : Mat n, IsDensityMatrix ρ := by
  obtain ⟨ρ, hρ⟩ := exists_density
  exact ⟨embed i ρ, embed_dens i ρ hρ⟩

theorem contraction_real {n : ℕ} (E : Fin n → QMap) (hE : ∀ j, IsQuantumChannel (E j)) (i : Fin n)
    (R : Mat n → Mat n → Prop)
    (hRT : ∀ ρ σ, R ρ σ → R (Tid E i ρ) (Tid E i σ))
    (hRU : ∀ U ∈ Matrix.unitaryGroup Qubit ℂ, ∀ ρ σ, R ρ σ →
      R (Lft i (AdU U) ρ) (Lft i (AdU U) σ))
    (hRtl : ∀ ρ σ, R ρ σ → traceLeft (splitAt i ρ) = traceLeft (splitAt i σ))
    (hRs : ∀ ρ σ, R ρ σ → R σ ρ) (hRr : ∀ ρ, IsDensityMatrix ρ → R ρ ρ)
    (hn : 0 < n) (H : Mat n) :
    sSup (Sset R (pullback (tensorChannel E) H)) ≤
      Supplement.specNorm (blochMatrix ⇑(E i)) * sSup (Sset R H) := by
  have hbdd := Sset_bdd R H
  have hK : 0 ≤ sSup (Sset R H) := by
    obtain ⟨ρ, hρ⟩ := exists_dens n i
    refine le_csSup_of_le hbdd (b := 0) ⟨ρ, ρ, hρ, hρ, hRr ρ hρ, by simp⟩ le_rfl
  apply Real.sSup_le _ (mul_nonneg (specNorm_nonneg' _) hK)
  rintro x ⟨ρ, σ, hρ, hσ, hR, rfl⟩
  have e0 : (pullback (tensorChannel E) H * (ρ - σ)).trace = (H * piLin E (ρ - σ)).trace :=
    pullback_trace (piLin E) H (ρ - σ)
  obtain ⟨m, p, ε, ρ', σ', hp, hsum, hε, hd, hmain⟩ :=
    move_decomp E hE i R hRT hRU hRtl ρ σ hρ hσ hR
  rw [e0, hmain]
  set c := Supplement.specNorm (blochMatrix ⇑(E i)) with hc
  set t : Fin m → ℝ := fun k => (H * (ρ' k - σ' k)).trace.re with ht
  have e1 : (H * ((c : ℂ) • ∑ k, ((p k * ε k : ℝ) : ℂ) • (ρ' k - σ' k))).trace.re =
      c * ∑ k, p k * (ε k * t k) := by
    simp only [Matrix.mul_smul, Matrix.mul_sum, Matrix.trace_smul, Matrix.trace_sum,
      Complex.re_sum, smul_eq_mul, Complex.re_ofReal_mul, ht]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    push_cast
    rw [mul_assoc]
  have e2 : ∀ k, ε k * t k ≤ sSup (Sset R H) := by
    intro k
    rcases hε k with h1 | h1
    · rw [h1, one_mul]
      exact le_csSup hbdd ⟨ρ' k, σ' k, (hd k).1, (hd k).2.1, (hd k).2.2, rfl⟩
    · rw [h1]
      refine le_csSup hbdd ⟨σ' k, ρ' k, (hd k).2.1, (hd k).1, hRs _ _ (hd k).2.2, ?_⟩
      simp only [ht, Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re, Matrix.mul_sub]
      ring
  rw [e1]
  refine mul_le_mul_of_nonneg_left ?_ (specNorm_nonneg' _)
  calc ∑ k, p k * (ε k * t k) ≤ ∑ k, p k * sSup (Sset R H) :=
        Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (e2 k) (hp k)
    _ = sSup (Sset R H) := by rw [← Finset.sum_mul, hsum, one_mul]

/-- The gauge candidates. -/
theorem gauge_nonneg {n : ℕ} (C : Set (Mat n)) (X : Mat n) : 0 ≤ gaugeNorm C X :=
  Real.sInf_nonneg fun _ hx => hx.1

theorem hull_mem_of_move {n : ℕ} (E : Fin n → QMap) (hE : ∀ j, IsQuantumChannel (E j)) (i : Fin n)
    (R : Mat n → Mat n → Prop) (C : Set (Mat n))
    (hRT : ∀ ρ σ, R ρ σ → R (Tid E i ρ) (Tid E i σ))
    (hRU : ∀ U ∈ Matrix.unitaryGroup Qubit ℂ, ∀ ρ σ, R ρ σ →
      R (Lft i (AdU U) ρ) (Lft i (AdU U) σ))
    (hRtl : ∀ ρ σ, R ρ σ → traceLeft (splitAt i ρ) = traceLeft (splitAt i σ))
    (hRs : ∀ ρ σ, R ρ σ → R σ ρ)
    (hC : ∀ ρ σ, IsDensityMatrix ρ → IsDensityMatrix σ → R ρ σ → ρ - σ ∈ C)
    (ρ σ : Mat n) (hρ : IsDensityMatrix ρ) (hσ : IsDensityMatrix σ) (h : R ρ σ) :
    piLin E (ρ - σ) ∈ Supplement.specNorm (blochMatrix ⇑(E i)) • convexHull ℝ C := by
  obtain ⟨m, p, ε, ρ', σ', hp, hsum, hε, hd, hmain⟩ :=
    move_decomp E hE i R hRT hRU hRtl ρ σ hρ hσ h
  rw [hmain]
  have e : ∑ k, ((p k * ε k : ℝ) : ℂ) • (ρ' k - σ' k) = ∑ k, p k • (ε k • (ρ' k - σ' k)) := by
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.coe_smul, mul_smul]
  have hmem : ∑ k, p k • (ε k • (ρ' k - σ' k)) ∈ convexHull ℝ C := by
    refine (convex_convexHull ℝ C).sum_mem (t := Finset.univ) (w := p)
      (z := fun k => ε k • (ρ' k - σ' k)) (fun k _ => hp k) hsum fun k _ => ?_
    apply subset_convexHull
    rcases hε k with h1 | h1
    · rw [h1, one_smul]; exact hC _ _ (hd k).1 (hd k).2.1 (hd k).2.2
    · rw [h1, neg_smul, one_smul, neg_sub]
      exact hC _ _ (hd k).2.1 (hd k).1 (hRs _ _ (hd k).2.2)
  rw [e, Complex.coe_smul]
  exact Set.smul_mem_smul_set hmem

theorem hull_zero {n : ℕ} (C : Set (Mat n)) (hC0 : (0 : Mat n) ∈ C) : (0 : Mat n) ∈ convexHull ℝ C :=
  subset_convexHull ℝ C hC0

theorem smul_hull_mono {n : ℕ} (C : Set (Mat n)) (hC0 : (0 : Mat n) ∈ C) {a b : ℝ} (ha : 0 ≤ a)
    (hab : a ≤ b) : a • convexHull ℝ C ⊆ b • convexHull ℝ C := by
  rintro _ ⟨w, hw, rfl⟩
  rcases eq_or_lt_of_le (ha.trans hab) with hb | hb
  · have : a = 0 := le_antisymm (hb ▸ hab) ha
    subst this
    refine ⟨w, hw, ?_⟩
    show b • w = (0 : ℝ) • w
    rw [← hb]
  · refine ⟨(a / b) • w, ?_, ?_⟩
    · exact (convex_convexHull ℝ C).smul_mem_of_zero_mem (hull_zero C hC0) hw
        ⟨div_nonneg ha hb.le, (div_le_one hb).2 hab⟩
    · show b • ((a / b) • w) = a • w
      rw [smul_smul]
      congr 1
      field_simp

theorem gauge_ratio_le {n : ℕ} (C : Set (Mat n)) (T : Mat n →ₗ[ℂ] Mat n) (M : ℝ) (hM : 0 ≤ M)
    (hT : ∀ Z ∈ C, T Z ∈ M • convexHull ℝ C) (X : Mat n) :
    gaugeNorm C (T X) / gaugeNorm C X ≤ M := by
  have stepA : ∀ Y ∈ convexHull ℝ C, T Y ∈ M • convexHull ℝ C := by
    intro Y hY
    have hconv : Convex ℝ ((T.restrictScalars ℝ) ⁻¹' (M • convexHull ℝ C)) :=
      ((convex_convexHull ℝ C).smul M).linear_preimage (T.restrictScalars ℝ)
    have : convexHull ℝ C ⊆ (T.restrictScalars ℝ) ⁻¹' (M • convexHull ℝ C) :=
      convexHull_min (fun Z hZ => hT Z hZ) hconv
    exact this hY
  have stepB : ∀ c : ℝ, 0 ≤ c → X ∈ c • convexHull ℝ C → T X ∈ (c * M) • convexHull ℝ C := by
    rintro c hc ⟨Y, hY, rfl⟩
    obtain ⟨W, hW, hWe⟩ := stepA Y hY
    refine ⟨W, hW, ?_⟩
    have : T (c • Y) = c • T Y := (T.restrictScalars ℝ).map_smul c Y
    rw [this, ← hWe]
    show (c * M) • W = c • (M • W)
    rw [smul_smul]
  by_cases hd : gaugeNorm C X = 0
  · rw [hd, div_zero]; exact hM
  have hdpos : 0 < gaugeNorm C X := lt_of_le_of_ne (gauge_nonneg C X) (Ne.symm hd)
  have hne : {c : ℝ | 0 ≤ c ∧ X ∈ c • convexHull ℝ C}.Nonempty := by
    by_contra hcon
    rw [Set.not_nonempty_iff_eq_empty] at hcon
    apply hd
    unfold gaugeNorm
    rw [hcon, Real.sInf_empty]
  have hbdd : ∀ Y : Mat n, BddBelow {c : ℝ | 0 ≤ c ∧ Y ∈ c • convexHull ℝ C} :=
    fun Y => ⟨0, fun c hc => hc.1⟩
  have key : gaugeNorm C (T X) ≤ M * gaugeNorm C X := by
    rcases eq_or_lt_of_le hM with hM0 | hMpos
    · obtain rfl : M = 0 := hM0.symm
      obtain ⟨c, hc⟩ := hne
      have := stepB c hc.1 hc.2
      rw [mul_zero] at this
      have h0 : (0 : ℝ) ∈ {c : ℝ | 0 ≤ c ∧ T X ∈ c • convexHull ℝ C} := ⟨le_rfl, this⟩
      have := csInf_le (hbdd (T X)) h0
      rw [zero_mul]
      exact this
    · have : gaugeNorm C (T X) / M ≤ gaugeNorm C X := by
        unfold gaugeNorm
        refine le_csInf hne fun c hc => ?_
        have hmem : c * M ∈ {c : ℝ | 0 ≤ c ∧ T X ∈ c • convexHull ℝ C} :=
          ⟨mul_nonneg hc.1 hM, stepB c hc.1 hc.2⟩
        have := csInf_le (hbdd (T X)) hmem
        rw [div_le_iff₀ hMpos]
        unfold gaugeNorm at this
        linarith
      rw [div_le_iff₀ hMpos] at this
      linarith
  rw [div_le_iff₀ hdpos]
  linarith

/-- The `ℝ`-linear functional `W ↦ Re Tr[H W]`. -/
noncomputable def ell {n : ℕ} (H : Mat n) : Mat n →ₗ[ℝ] ℝ where
  toFun W := (H * W).trace.re
  map_add' W W' := by simp [Matrix.mul_add, Matrix.trace_add]
  map_smul' r W := by simp [Matrix.mul_smul, Matrix.trace_smul]

noncomputable def Vm (v : Fin 3 → ℝ) : Matrix Qubit Qubit ℂ := ∑ b : Fin 3, ((v b : ℝ) : ℂ) • pauli b

theorem Vm_eq (v : Fin 3 → ℝ) : Vm v =
    !![(v 2 : ℂ), (v 0 : ℂ) - Complex.I * (v 1); (v 0 : ℂ) + Complex.I * (v 1), -(v 2 : ℂ)] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Vm, pauli, Fin.sum_univ_three] <;> ring

theorem Vm_herm (v : Fin 3 → ℝ) : (Vm v)ᴴ = Vm v := by
  rw [Vm_eq]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.conjTranspose_apply, Complex.conj_ofReal] <;> ring

theorem Vm_sq (v : Fin 3 → ℝ) (hv : ∑ b, (v b) ^ 2 = 1) : Vm v * Vm v = 1 := by
  rw [Vm_eq]
  simp only [Fin.sum_univ_three] at hv
  have hv' : ((v 0 : ℂ)) ^ 2 + (v 1 : ℂ) ^ 2 + (v 2 : ℂ) ^ 2 = 1 := by exact_mod_cast hv
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    first
    | ring1
    | linear_combination hv'
    | linear_combination (-1 : ℂ) * hv'
    | linear_combination hv' + (-(v 1 : ℂ) ^ 2) * Complex.I_sq
    | linear_combination (-1 : ℂ) * hv' + ((v 1 : ℂ) ^ 2) * Complex.I_sq

theorem Vm_trace (v : Fin 3 → ℝ) : (Vm v).trace = 0 := by
  rw [Vm_eq]; simp [Matrix.trace, Fin.sum_univ_two]

noncomputable def Pm (v : Fin 3 → ℝ) : Matrix Qubit Qubit ℂ := (1 / 2 : ℂ) • (1 + Vm v)

theorem Pm_psd (v : Fin 3 → ℝ) (hv : ∑ b, (v b) ^ 2 = 1) : (Pm v).PosSemidef := by
  have hh : (Pm v)ᴴ = Pm v := by
    simp [Pm, Matrix.conjTranspose_smul, Matrix.conjTranspose_add, Vm_herm]
  have hsq : (Pm v)ᴴ * Pm v = Pm v := by
    rw [hh]
    simp only [Pm, Matrix.smul_mul, Matrix.mul_smul, smul_smul, Matrix.add_mul, Matrix.mul_add,
      Matrix.one_mul, Matrix.mul_one, Vm_sq v hv]
    ext i j
    simp only [Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
    ring
  rw [← hsq]
  exact Matrix.posSemidef_conjTranspose_mul_self _

theorem Pm_neg (v : Fin 3 → ℝ) : (1 : Matrix Qubit Qubit ℂ) - Pm v = Pm (fun b => - v b) := by
  have : Vm (fun b => - v b) = - Vm v := by
    simp [Vm]
  simp only [Pm, this]
  ext i j
  simp only [Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, Matrix.neg_apply, smul_eq_mul, Matrix.one_apply]
  by_cases h : i = j <;> simp [h] <;> ring

theorem Pm_effect (v : Fin 3 → ℝ) (hv : ∑ b, (v b) ^ 2 = 1) : IsEffect (Pm v) := by
  refine ⟨Pm_psd v hv, ?_⟩
  rw [Pm_neg]
  exact Pm_psd _ (by simpa using hv)

theorem trPb (w : Fin 3 → ℝ) (b : Fin 3) : (Pm w * pauli b).trace = (w b : ℂ) := by
  rw [Pm, Vm_eq]
  fin_cases b <;> simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_two, pauli] <;> ring_nf <;> simp [Complex.I_sq]

theorem trP_E (E : QMap) (hE : IsQuantumChannel E) (v w : Fin 3 → ℝ) :
    (Pm w * E (Vm v)).trace = ((∑ b, w b * (blochMatrix ⇑E *ᵥ v) b : ℝ) : ℂ) := by
  have h1 : E (Vm v) = ∑ a, ∑ b, ((v a * blochMatrix ⇑E b a : ℝ) : ℂ) • pauli b := by
    simp only [Vm, map_sum, map_smul, E_expand E hE, Finset.smul_sum, smul_smul]
    push_cast
    rfl
  rw [h1]
  simp only [Matrix.mul_sum, Matrix.trace_sum, Matrix.mul_smul, Matrix.trace_smul, trPb,
    smul_eq_mul, Matrix.mulVec, dotProduct]
  push_cast
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  ring

theorem liftEff_split {n : ℕ} (i : Fin n) (P : Matrix Qubit Qubit ℂ) (a1 b1 : Qubit)
    (r r' : Cc n i) :
    liftEff i P ((splitEquiv i).symm (a1, r)) ((splitEquiv i).symm (b1, r')) =
      P a1 b1 * (if r = r' then 1 else 0) := by
  simp only [liftEff, Matrix.of_apply]
  rw [symm_i, symm_i]
  congr 1
  by_cases h : r = r'
  · subst h
    rw [if_pos rfl, if_pos]
    intro j hj
    have e1 := symm_ne i a1 r ⟨j, hj⟩
    have e2 := symm_ne i b1 r ⟨j, hj⟩
    simp only at e1 e2
    rw [e1, e2]
  · rw [if_neg h, if_neg]
    intro hh
    apply h
    funext j
    have := hh j.1 j.2
    simpa [symm_ne] using this

theorem liftEff_eq {n : ℕ} (i : Fin n) (P : Matrix Qubit Qubit ℂ) :
    liftEff i P = Matrix.reindex (splitEquiv i).symm (splitEquiv i).symm
      (Matrix.kronecker P (1 : Matrix (Cc n i) (Cc n i) ℂ)) := by
  ext y y'
  obtain ⟨⟨a, r⟩, rfl⟩ := (splitEquiv i).symm.surjective y
  obtain ⟨⟨b, r'⟩, rfl⟩ := (splitEquiv i).symm.surjective y'
  rw [liftEff_split]
  simp [Matrix.reindex_apply, Matrix.kronecker_apply, Matrix.one_apply]

theorem liftEff_effect {n : ℕ} (i : Fin n) {P : Matrix Qubit Qubit ℂ} (hP : IsEffect P) :
    IsEffect (liftEff i P) := by
  have key : ∀ Q : Matrix Qubit Qubit ℂ, Q.PosSemidef → (liftEff i Q).PosSemidef := by
    intro Q hQ
    rw [liftEff_eq]
    exact (hQ.kronecker (Matrix.PosSemidef.one (n := Cc n i) (R := ℂ))).submatrix _
  refine ⟨key P hP.1, ?_⟩
  have : (1 : Mat n) - liftEff i P = liftEff i (1 - P) := by
    ext y y'
    obtain ⟨⟨a, r⟩, rfl⟩ := (splitEquiv i).symm.surjective y
    obtain ⟨⟨b, r'⟩, rfl⟩ := (splitEquiv i).symm.surjective y'
    simp only [Matrix.sub_apply, liftEff_split, Matrix.one_apply, EmbeddingLike.apply_eq_iff_eq,
      Prod.mk.injEq]
    by_cases h1 : a = b <;> by_cases h2 : r = r' <;> simp [h1, h2]
  rw [this]
  exact key _ hP.2

theorem embed_nb {n : ℕ} (i : Fin n) (ρ σ : Matrix Qubit Qubit ℂ) (hσ : IsDensityMatrix σ)
    (hρ : IsDensityMatrix ρ) : NeighborAt i (embed i ρ) (embed i σ) := by
  refine ⟨replChan σ, replChan_isChannel σ hσ, Or.inl ?_⟩
  ext ⟨p1, p2⟩ ⟨q1, q2⟩
  simp only [applyFirst, Matrix.of_apply, splitAt_apply, embed_symm, replChan_apply,
    Matrix.smul_apply, smul_eq_mul]
  by_cases h : p2 = (fun _ => 0) ∧ q2 = (fun _ => 0)
  · simp only [h, and_self, if_true]
    have : (Matrix.of fun i_1 i' : Qubit => ρ i_1 i').trace = 1 := hρ.2
    rw [this, one_mul]
  · simp only [h, if_false]
    simp [Matrix.trace]

theorem fnorm_sq (Θ : Matrix (Fin 3) (Fin 3) ℝ) (y : Fin 3 → ℝ) :
    ‖(LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Θ)) (WithLp.toLp 2 y)‖ ^ 2 =
      ∑ b, (Θ *ᵥ y) b ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq, Matrix.toEuclideanLin_toLp]

theorem xnorm_sq (y : Fin 3 → ℝ) : ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖ ^ 2 =
    ∑ b, y b ^ 2 := by
  simp [EuclideanSpace.norm_sq_eq]

theorem exists_unit_vec (Θ : Matrix (Fin 3) (Fin 3) ℝ) (ub : ℝ) (h : ub < Supplement.specNorm Θ) :
    ∃ v : Fin 3 → ℝ, ∑ b, (v b) ^ 2 = 1 ∧ ub < Real.sqrt (∑ b, (Θ *ᵥ v) b ^ 2) := by
  by_cases hub : ub < 0
  · refine ⟨Pi.single 0 1, ?_, lt_of_lt_of_le hub (Real.sqrt_nonneg _)⟩
    simp [Fin.sum_univ_three, Pi.single_apply]
  push_neg at hub
  set f := LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin Θ) with hf
  obtain ⟨x, hx1, hx2⟩ := f.exists_lt_apply_of_lt_opNorm (show ub < ‖f‖ from h)
  obtain ⟨y, rfl⟩ : ∃ y : Fin 3 → ℝ, x = WithLp.toLp 2 y := ⟨x.ofLp, by simp⟩
  have hpos : 0 < ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖ := by
    rcases eq_or_lt_of_le (norm_nonneg (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))) with h0 | h0
    · exfalso
      have : (WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3)) = 0 := norm_eq_zero.1 h0.symm
      rw [this, map_zero, norm_zero] at hx2
      linarith
    · exact h0
  set N := ‖(WithLp.toLp 2 y : EuclideanSpace ℝ (Fin 3))‖ with hN
  have hN2 : ∑ b, y b ^ 2 = N ^ 2 := (xnorm_sq y).symm
  refine ⟨fun b => y b / N, ?_, ?_⟩
  · simp only [div_pow, ← Finset.sum_div, hN2]
    field_simp
  · have e : (Θ *ᵥ fun b => y b / N) = N⁻¹ • (Θ *ᵥ y) := by
      ext b
      simp [Matrix.mulVec, dotProduct, div_eq_inv_mul, Finset.mul_sum, mul_left_comm]
    have e2 : ∑ b, ((Θ *ᵥ fun b => y b / N) b) ^ 2 = (‖f (WithLp.toLp 2 y)‖ / N) ^ 2 := by
      rw [e, div_pow, hf, fnorm_sq Θ y]
      simp only [Pi.smul_apply, smul_eq_mul, mul_pow, ← Finset.mul_sum]
      rw [inv_pow, inv_mul_eq_div]
    rw [e2, Real.sqrt_sq (div_nonneg (norm_nonneg _) hpos.le)]
    rw [lt_div_iff₀ hpos]
    nlinarith [norm_nonneg (f (WithLp.toLp 2 y))]

theorem exists_unit_w (u : Fin 3 → ℝ) :
    ∃ w : Fin 3 → ℝ, ∑ b, w b ^ 2 = 1 ∧ ∑ b, w b * u b = Real.sqrt (∑ b, u b ^ 2) := by
  by_cases h : ∑ b, u b ^ 2 = 0
  · refine ⟨Pi.single 0 1, by simp [Fin.sum_univ_three, Pi.single_apply], ?_⟩
    rw [h, Real.sqrt_zero]
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun b _ => sq_nonneg (u b))).1 h 0 (Finset.mem_univ _)
    simp [Fin.sum_univ_three, Pi.single_apply, pow_eq_zero_iff] at this ⊢
    simp [this]
  · have hpos : 0 < ∑ b, u b ^ 2 := lt_of_le_of_ne (Finset.sum_nonneg fun b _ => sq_nonneg _) (Ne.symm h)
    have hN : 0 < Real.sqrt (∑ b, u b ^ 2) := Real.sqrt_pos.2 hpos
    have hN2 := Real.sq_sqrt hpos.le
    refine ⟨fun b => u b / Real.sqrt (∑ b, u b ^ 2), ?_, ?_⟩
    · simp only [div_pow, ← Finset.sum_div, hN2]
      exact div_self hpos.ne'
    · simp only [div_mul_eq_mul_div, ← Finset.sum_div]
      have : ∑ b, u b * u b = ∑ b, u b ^ 2 := Finset.sum_congr rfl fun b _ => (sq (u b)).symm
      rw [this, div_eq_iff hN.ne', ← sq, hN2]

theorem Pm_trace (v : Fin 3 → ℝ) : (Pm v).trace = 1 := by
  simp [Pm, Matrix.trace_add, Vm_trace, Matrix.trace_smul, Matrix.trace_one]

theorem Pm_dens (v : Fin 3 → ℝ) (hv : ∑ b, (v b) ^ 2 = 1) : IsDensityMatrix (Pm v) :=
  ⟨Pm_psd v hv, Pm_trace v⟩

theorem Pm_sub (v : Fin 3 → ℝ) : Pm v - (1 - Pm v) = Vm v := by
  ext i j
  simp only [Pm, Matrix.sub_apply, Matrix.smul_apply, Matrix.add_apply, smul_eq_mul]
  ring

theorem tr_Pm_Vm (v : Fin 3 → ℝ) (hv : ∑ b, (v b) ^ 2 = 1) : (Pm v * Vm v).trace = 1 := by
  have : Pm v * Vm v = (1 / 2 : ℂ) • (Vm v + 1) := by
    simp only [Pm, Matrix.smul_mul, Matrix.add_mul, Matrix.one_mul, Vm_sq v hv]
  rw [this, Matrix.trace_smul, Matrix.trace_add, Vm_trace, Matrix.trace_one]
  simp

theorem gauge_ge' {n : ℕ} (C : Set (Mat n)) (H : Mat n) (hH : ∀ Z ∈ C, (H * Z).trace.re ≤ 1)
    (Y : Mat n) (hY : ∃ c : ℝ, 0 ≤ c ∧ Y ∈ c • convexHull ℝ C) :
    (H * Y).trace.re ≤ gaugeNorm C Y := by
  have hconv : Convex ℝ {W : Mat n | ell H W ≤ 1} := convex_halfSpace_le (ell H).isLinear 1
  have hsub : convexHull ℝ C ⊆ {W : Mat n | ell H W ≤ 1} := convexHull_min hH hconv
  unfold gaugeNorm
  obtain ⟨c0, hc0, hY0⟩ := hY
  refine le_csInf ⟨c0, hc0, hY0⟩ ?_
  rintro c ⟨hc, W, hW, rfl⟩
  have := hsub hW
  simp only [Set.mem_ofPred_eq] at this
  have e : (H * (c • W)).trace.re = c * ell H W := by
    show ell H (c • W) = _
    rw [map_smul, smul_eq_mul]
  rw [e]
  nlinarith

theorem lower_elem {n : ℕ} (E : Fin n → QMap) (hE : ∀ j, IsQuantumChannel (E j)) (i : Fin n)
    (C : Set (Mat n))
    (hCnb : ∀ ρ σ, IsDensityMatrix ρ → IsDensityMatrix σ → NeighborAt i ρ σ → ρ - σ ∈ C)
    (hCdiff : ∀ Z ∈ C, ∃ ρ σ : Mat n, IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ Z = ρ - σ)
    (hTX : ∀ ρ σ, IsDensityMatrix ρ → IsDensityMatrix σ → NeighborAt i ρ σ →
      ∃ c : ℝ, 0 ≤ c ∧ piLin E (ρ - σ) ∈ c • convexHull ℝ C)
    (v : Fin 3 → ℝ) (hv : ∑ b, v b ^ 2 = 1) :
    ∃ X : Mat n, X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
      Real.sqrt (∑ b, (blochMatrix ⇑(E i) *ᵥ v) b ^ 2) ≤
        gaugeNorm C (piLin E X) / gaugeNorm C X := by
  have hqp : IsDensityMatrix (Pm v) := Pm_dens v hv
  have hqm : IsDensityMatrix (1 - Pm v) := by
    rw [Pm_neg]; exact Pm_dens _ (by simpa using hv)
  have hρp : IsDensityMatrix (embed i (Pm v)) := embed_dens i _ hqp
  have hρm : IsDensityMatrix (embed i (1 - Pm v)) := embed_dens i _ hqm
  have hnb : NeighborAt i (embed i (Pm v)) (embed i (1 - Pm v)) := embed_nb i _ _ hqm hqp
  set X : Mat n := embed i (Pm v) - embed i (1 - Pm v) with hX
  have hXC : X ∈ C := hCnb _ _ hρp hρm hnb
  have hEff : ∀ w : Fin 3 → ℝ, ∑ b, w b ^ 2 = 1 → ∀ Z ∈ C, (liftEff i (Pm w) * Z).trace.re ≤ 1 := by
    intro w hw Z hZ
    obtain ⟨ρ, σ, hρ, hσ, rfl⟩ := hCdiff Z hZ
    have hM := liftEff_effect i (Pm_effect w hw)
    have h1 := effectProb_le_one _ ρ hM hρ
    have h2 := effectProb_nonneg _ σ hM hσ.1
    unfold effectProb at h1 h2
    rw [Matrix.mul_sub, Matrix.trace_sub, Complex.sub_re]
    linarith
  have hid : ∀ Y : Mat n, tensorChannel (fun _ : Fin n => (LinearMap.id : QMap)) Y = Y :=
    fun Y => LinearMap.congr_fun piLin_id Y
  -- the pairing with the test effect for `v`
  have hTr1 : (liftEff i (Pm v) * X).trace = 1 := by
    have a1 := trace_liftEff_embed n (fun _ => (LinearMap.id : QMap)) (fun _ => idChan) i (Pm v) (Pm v)
    have a2 := trace_liftEff_embed n (fun _ => (LinearMap.id : QMap)) (fun _ => idChan) i (Pm v)
      (1 - Pm v)
    rw [hid] at a1 a2
    rw [hX, Matrix.mul_sub, Matrix.trace_sub, a1, a2]
    simp only [LinearMap.id_apply]
    rw [← Matrix.trace_sub, ← Matrix.mul_sub, Pm_sub, tr_Pm_Vm v hv]
  obtain ⟨w, hw1, hw2⟩ := exists_unit_w (blochMatrix ⇑(E i) *ᵥ v)
  have hTr2 : (liftEff i (Pm w) * piLin E X).trace =
      ((Real.sqrt (∑ b, (blochMatrix ⇑(E i) *ᵥ v) b ^ 2) : ℝ) : ℂ) := by
    have a1 := trace_liftEff_embed n E hE i (Pm w) (Pm v)
    have a2 := trace_liftEff_embed n E hE i (Pm w) (1 - Pm v)
    change (liftEff i (Pm w) * piLin E (embed i (Pm v))).trace = _ at a1
    change (liftEff i (Pm w) * piLin E (embed i (1 - Pm v))).trace = _ at a2
    rw [hX, map_sub, Matrix.mul_sub, Matrix.trace_sub, a1, a2, ← Matrix.trace_sub,
      ← Matrix.mul_sub, ← map_sub, Pm_sub, trP_E (E i) (hE i) v w, hw2]
  have hX1 : 1 ≤ gaugeNorm C X := by
    have := gauge_ge' C (liftEff i (Pm v)) (hEff v hv) X ⟨1, zero_le_one, by simpa using subset_convexHull ℝ C hXC⟩
    rw [hTr1] at this
    simpa using this
  have hX2 : gaugeNorm C X ≤ 1 := by
    unfold gaugeNorm
    exact csInf_le ⟨0, fun c hc => hc.1⟩ ⟨zero_le_one, by simpa using subset_convexHull ℝ C hXC⟩
  have hX3 : gaugeNorm C X = 1 := le_antisymm hX2 hX1
  refine ⟨X, hρp.1.isHermitian.sub hρm.1.isHermitian, ?_, ?_, ?_⟩
  · rw [hX, Matrix.trace_sub, hρp.2, hρm.2, sub_self]
  · intro h0
    rw [h0, Matrix.mul_zero, Matrix.trace_zero] at hTr1
    exact zero_ne_one hTr1
  · rw [hX3, div_one]
    obtain ⟨c, hc, hmem⟩ := hTX _ _ hρp hρm hnb
    have := gauge_ge' C (liftEff i (Pm w)) (hEff w hw1) (piLin E X) ⟨c, hc, hmem⟩
    rw [hTr2, Complex.ofReal_re] at this
    exact this


theorem tl_tid_em {n : ℕ} (E : Fin n → QMap) (i : Fin n) (U : Matrix Qubit Qubit ℂ)
    (hU : U ∈ Matrix.unitaryGroup Qubit ℂ) {ρ σ : Mat n}
    (h : traceLeft (splitAt i ρ) = traceLeft (splitAt i σ)) :
    traceLeft (splitAt i (Lft i (AdU U) ρ)) = traceLeft (splitAt i (Lft i (AdU U) σ)) := by
  rw [tl_lft i (AdU U) (adU_chan (unitary_left hU)).2, tl_lft i (AdU U) (adU_chan (unitary_left hU)).2, h]

theorem part_gauge {n : ℕ} (hn : 0 < n) (E : Fin n → QMap) (hE : ∀ j, IsQuantumChannel (E j))
    (C : Set (Mat n)) (R : Fin n → Mat n → Mat n → Prop)
    (hRT : ∀ i ρ σ, R i ρ σ → R i (Tid E i ρ) (Tid E i σ))
    (hRU : ∀ i, ∀ U ∈ Matrix.unitaryGroup Qubit ℂ, ∀ ρ σ, R i ρ σ →
      R i (Lft i (AdU U) ρ) (Lft i (AdU U) σ))
    (hRtl : ∀ i ρ σ, R i ρ σ → traceLeft (splitAt i ρ) = traceLeft (splitAt i σ))
    (hRs : ∀ i ρ σ, R i ρ σ → R i σ ρ)
    (hC : ∀ i ρ σ, IsDensityMatrix ρ → IsDensityMatrix σ → R i ρ σ → ρ - σ ∈ C)
    (hCdec : ∀ Z ∈ C, ∃ i, ∃ ρ σ : Mat n, IsDensityMatrix ρ ∧ IsDensityMatrix σ ∧ R i ρ σ ∧
      Z = ρ - σ)
    (hNb : ∀ i ρ σ, IsDensityMatrix ρ → IsDensityMatrix σ → NeighborAt i ρ σ → R i ρ σ) :
    IsLUB {x : ℝ | ∃ X : Mat n, X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧
        x = gaugeNorm C (piLin E X) / gaugeNorm C X}
      (⨆ i : Fin n, Supplement.specNorm (blochMatrix ⇑(E i))) := by
  set M := ⨆ i : Fin n, Supplement.specNorm (blochMatrix ⇑(E i)) with hMdef
  have hle : ∀ i, Supplement.specNorm (blochMatrix ⇑(E i)) ≤ M := fun i =>
    le_ciSup (f := fun i : Fin n => Supplement.specNorm (blochMatrix ⇑(E i)))
      (Set.finite_range _).bddAbove i
  have hMnn : 0 ≤ M := (specNorm_nonneg' _).trans (hle ⟨0, hn⟩)
  have hC0 : (0 : Mat n) ∈ C := by
    obtain ⟨ρ, hρ⟩ := exists_dens n ⟨0, hn⟩
    have := hC ⟨0, hn⟩ ρ ρ hρ hρ (hNb _ _ _ hρ hρ (nb_refl _ _))
    simpa using this
  have hmem : ∀ i ρ σ, IsDensityMatrix ρ → IsDensityMatrix σ → R i ρ σ →
      piLin E (ρ - σ) ∈ Supplement.specNorm (blochMatrix ⇑(E i)) • convexHull ℝ C :=
    fun i ρ σ hρ hσ h => hull_mem_of_move E hE i (R i) C (hRT i) (hRU i) (hRtl i) (hRs i)
      (hC i) ρ σ hρ hσ h
  constructor
  · rintro x ⟨X, -, -, -, rfl⟩
    refine gauge_ratio_le C (piLin E) M hMnn ?_ X
    intro Z hZ
    obtain ⟨i, ρ, σ, hρ, hσ, h, rfl⟩ := hCdec Z hZ
    exact smul_hull_mono C hC0 (specNorm_nonneg' _) (hle i) (hmem i ρ σ hρ hσ h)
  · intro ub hub
    by_contra hlt
    push_neg at hlt
    haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    obtain ⟨i0, hi0⟩ := exists_eq_ciSup_of_finite (f := fun i : Fin n =>
      Supplement.specNorm (blochMatrix ⇑(E i)))
    have hlt' : ub < Supplement.specNorm (blochMatrix ⇑(E i0)) := by
      have : Supplement.specNorm (blochMatrix ⇑(E i0)) = M := hi0
      rw [this]; exact hlt
    obtain ⟨v, hv1, hv2⟩ := exists_unit_vec _ ub hlt'
    obtain ⟨X, hXh, hXt, hX0, hXr⟩ := lower_elem E hE i0 C
      (fun ρ σ hρ hσ h => hC i0 ρ σ hρ hσ (hNb _ _ _ hρ hσ h))
      (fun Z hZ => by
        obtain ⟨i, ρ, σ, hρ, hσ, -, rfl⟩ := hCdec Z hZ
        exact ⟨ρ, σ, hρ, hσ, rfl⟩)
      (fun ρ σ hρ hσ h => ⟨_, specNorm_nonneg' _, hmem i0 ρ σ hρ hσ (hNb _ _ _ hρ hσ h)⟩)
      v hv1
    have := hub ⟨X, hXh, hXt, hX0, rfl⟩
    linarith

end GuanQinQDP.Dev.Transport
end

section
open QAlgorithms GuanQinQDP.Restricted WildeQIT.EntBreaking
open scoped Matrix ComplexOrder

namespace GuanQinQDP.Restricted.Supplement

open GuanQinQDP.Dev.Transport

theorem chk_transport_contraction {n : ℕ} (hn : 0 < n)
    (E : Fin n → (Matrix Qubit Qubit ℂ →ₗ[ℂ] Matrix Qubit Qubit ℂ))
    (hE : ∀ i, IsQuantumChannel (E i)) :
    (∀ H : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ, H.IsHermitian → ∀ i : Fin n,
      kappa i (pullback (tensorChannel E) H) ≤ specNorm (blochMatrix ⇑(E i)) * kappa i H ∧
      lambdaEM i (pullback (tensorChannel E) H) ≤ specNorm (blochMatrix ⇑(E i)) * lambdaEM i H) ∧
    IsLUB {x : ℝ | ∃ X : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ,
        X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧ x = normLO (tensorChannel E X) / normLO X}
      (⨆ i : Fin n, specNorm (blochMatrix ⇑(E i))) ∧
    IsLUB {x : ℝ | ∃ X : Matrix (Fin n → Qubit) (Fin n → Qubit) ℂ,
        X.IsHermitian ∧ X.trace = 0 ∧ X ≠ 0 ∧ x = normW1 (tensorChannel E X) / normW1 X}
      (⨆ i : Fin n, specNorm (blochMatrix ⇑(E i))) := by
  refine ⟨fun H _ i => ⟨?_, ?_⟩, ?_, ?_⟩
  · exact contraction_real E hE i (NeighborAt i) (fun ρ σ => nb_tid E i)
      (fun U hU ρ σ => nb_conj i hU) (fun ρ σ => nb_tl i) (fun ρ σ => nb_symm i)
      (fun ρ _ => nb_refl i ρ) hn H
  · exact contraction_real E hE i (fun ρ σ => traceLeft (splitAt i ρ) = traceLeft (splitAt i σ))
      (fun ρ σ => tl_tid_eq E i) (fun U hU ρ σ => tl_tid_em E i U hU) (fun ρ σ h => h)
      (fun ρ σ h => h.symm) (fun ρ _ => rfl) hn H
  · refine part_gauge hn E hE (movesLO n) (fun i => NeighborAt i)
      (fun i ρ σ => nb_tid E i) (fun i U hU ρ σ => nb_conj i hU) (fun i ρ σ => nb_tl i)
      (fun i ρ σ => nb_symm i) ?_ ?_ (fun i ρ σ _ _ h => h)
    · exact fun i ρ σ hρ hσ h => ⟨i, ρ, σ, hρ, hσ, h, rfl⟩
    · rintro Z ⟨i, ρ, σ, hρ, hσ, h, rfl⟩
      exact ⟨i, ρ, σ, hρ, hσ, h, rfl⟩
  · refine part_gauge hn E hE (movesEM n)
      (fun i ρ σ => traceLeft (splitAt i ρ) = traceLeft (splitAt i σ))
      (fun i ρ σ => tl_tid_eq E i) (fun i U hU ρ σ => tl_tid_em E i U hU)
      (fun i ρ σ h => h) (fun i ρ σ h => h.symm) ?_ ?_ (fun i ρ σ _ _ h => nb_tl i h)
    · exact fun i ρ σ hρ hσ h => ⟨i, ρ, σ, hρ, hσ, h, rfl⟩
    · rintro Z ⟨i, ρ, σ, hρ, hσ, h, rfl⟩
      exact ⟨i, ρ, σ, hρ, hσ, h, rfl⟩

end GuanQinQDP.Restricted.Supplement
end
end

theorem solution : type_of% @GuanQinQDP.Restricted.Supplement.chk_transport_contraction := @GuanQinQDP.Restricted.Supplement.chk_transport_contraction
