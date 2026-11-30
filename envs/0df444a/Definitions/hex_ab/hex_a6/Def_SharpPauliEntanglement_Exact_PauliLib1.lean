-- Prove2me | Definitions.hex_ab.hex_a6.Def_SharpPauliEntanglement_Exact_PauliLib1
-- name    : SharpPauliEntanglement_Exact_PauliLib1
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-29T00:10:55.48757+00:00
-- url     : https://prove2.me/theorems/aba60508-7f55-5013-9fe2-e2b02a0f3928
-- title:
--   Pauli algebra toolkit I: tensor products, Pauli words, coefficients and the Pauli 1-norm
-- statement:
--   Shared algebraic toolkit for finite Pauli models, part 1 (support lemmas only; no new mathematical objects except the letterwise Pauli word product).
--
--   For a finite qubit register $Q$ and operators indexed by bit strings $Q\to\{0,1\}$:
--
--   1. **Tensor products.** $\big(\bigotimes_q M_q\big)\big(\bigotimes_q N_q\big)=\bigotimes_q M_qN_q$, $\operatorname{Tr}\bigotimes_q M_q=\prod_q\operatorname{Tr}M_q$, and the (conjugate) transpose acts factorwise.
--   2. **Pauli words.** Each Pauli word $P$ is Hermitian with $P^2=I$; two words either commute or anticommute, and words with disjoint supports commute; $\operatorname{Tr}P=0$ unless $P=I$; $PR=c\,(P\cdot R)$ with $|c|=1$, where $P\cdot R$ is the letterwise product (phases dropped). Anticommuting terms of a Pauli Hamiltonian overlap, i.e. $A\subseteq G$.
--   3. **Pauli coefficients.** $\tau(P^\dagger R)=\delta_{PR}$ (orthogonality), every operator expands as $M=\sum_P m_PP$ with $m_P=\tau(P^\dagger M)$, and Hermitian operators have real coefficients.
--   4. **Pauli 1-norm** $\|M\|_{P,1}=\sum_P|m_P|$: it is a continuous seminorm with $\|P\|_{P,1}=1$ and is submultiplicative, $\|MN\|_{P,1}\le\|M\|_{P,1}\|N\|_{P,1}$ (Eq. (2.3) of the source).
--
--   These are the standard facts listed in Section 2 of the source and are used by the proofs of Lemmas 3.1, 3.4, 3.5, Proposition 3.2 and the sharpness construction.
-- source:
--   Bobak T. Kiani, Sharp universal death of entanglement threshold for Pauli Hamiltonians, STOC 2027 submission #159, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/159.pdf, Section 2 (p. 8, Eqs. (2.2)-(2.3)), Lemma 3.1 (p. 9), proof of Proposition 3.2 (p. 10)

import Definitions.hex_d6.hex_26.Def_SharpPauliEntanglement_Exact_Polymers
set_option autoImplicit false
noncomputable section
attribute [local instance] Classical.decEq Classical.propDecidable
open scoped BigOperators Matrix
namespace SharpPauliEntanglement.Exact
section TensorOp
variable {Q : Type} [Fintype Q]
theorem tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply]
  rw [Finset.prod_univ_sum]
  simp only [Fintype.piFinset_univ, ← Finset.prod_mul_distrib]
theorem tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra hc; push Not at hc; exact h (funext hc)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])
theorem trace_tensorOp (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp]
  rw [Fintype.prod_sum]
theorem conjTranspose_tensorOp (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M)ᴴ = tensorOp (fun q => (M q)ᴴ) := by
  ext a b
  simp [tensorOp, Matrix.conjTranspose_apply]
theorem transpose_tensorOp (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M)ᵀ = tensorOp (fun q => (M q)ᵀ) := by
  ext a b
  simp [tensorOp, Matrix.transpose_apply]
end TensorOp
section Single
theorem pauli1_mul_self (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]
theorem pauli1_isHermitian (a : Fin 4) : (pauli1 a).IsHermitian := by
  fin_cases a <;> ext i j <;> fin_cases i <;> fin_cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.conjTranspose_apply]
theorem pauli1_comm_or_anticomm (a b : Fin 4) :
    pauli1 a * pauli1 b = pauli1 b * pauli1 a ∨
      pauli1 a * pauli1 b = -(pauli1 b * pauli1 a) := by
  fin_cases a <;> fin_cases b <;>
  first
  | (left; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]; done))
  | (right; ext i j; fin_cases i <;> fin_cases j <;>
      (simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.mul_apply]; done))
theorem trace_pauli1 (a : Fin 4) : (pauli1 a).trace = if a = 0 then 2 else 0 := by
  fin_cases a <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace]
end Single
theorem PL_tensorOp_smul {Q : Type} [Fintype Q] (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp [tensorOp, Finset.prod_mul_distrib]
theorem PL_pauli1_zero : pauli1 0 = 1 := by simp [pauli1]
theorem PL_prod_pm_one {Q : Type} [Fintype Q] (ε : Q → ℂ) (h : ∀ q, ε q = 1 ∨ ε q = -1) :
    (∏ q, ε q) = 1 ∨ (∏ q, ε q) = -1 := by
  classical
  induction (Finset.univ : Finset Q) using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    rcases h a with h1 | h1 <;> rcases ih with h2 | h2 <;> simp [h1, h2]
section PauliOp
variable {Q : Type} [Fintype Q]
theorem PL_mem_pauliSupport (P : PauliWord Q) (q : Q) : q ∈ pauliSupport P ↔ P q ≠ 0 := by
  unfold pauliSupport; simp
theorem pauliOp_mul_self (P : PauliWord Q) : pauliOp P * pauliOp P = 1 := by
  simp only [pauliOp, tensorOp_mul, pauli1_mul_self, tensorOp_one]
theorem pauliOp_isHermitian (P : PauliWord Q) : (pauliOp P).IsHermitian := by
  unfold Matrix.IsHermitian pauliOp
  rw [conjTranspose_tensorOp]
  congr 1
  funext q
  exact pauli1_isHermitian (P q)
theorem pauliOp_commute_or_anticommute (P R : PauliWord Q) :
    Commute (pauliOp P) (pauliOp R) ∨ pauliOp P * pauliOp R = -(pauliOp R * pauliOp P) := by
  classical
  let ε : Q → ℂ := fun q =>
    if pauli1 (P q) * pauli1 (R q) = pauli1 (R q) * pauli1 (P q) then 1 else -1
  have hε : ∀ q, pauli1 (P q) * pauli1 (R q) = ε q • (pauli1 (R q) * pauli1 (P q)) := by
    intro q
    simp only [ε]
    split_ifs with h
    · simp [h]
    · rcases pauli1_comm_or_anticomm (P q) (R q) with h' | h'
      · exact absurd h' h
      · simp [h']
  have key : pauliOp P * pauliOp R = (∏ q, ε q) • (pauliOp R * pauliOp P) := by
    simp only [pauliOp, tensorOp_mul]
    rw [← PL_tensorOp_smul]
    congr 1
    funext q
    exact hε q
  have hpm : ∀ q, ε q = 1 ∨ ε q = -1 := by
    intro q; simp only [ε]; split_ifs <;> simp
  rcases PL_prod_pm_one ε hpm with h | h
  · left; rw [Commute, SemiconjBy, key, h, one_smul]
  · right; rw [key, h, neg_one_smul]
theorem pauliOp_commute_of_disjoint (P R : PauliWord Q)
    (h : Disjoint (pauliSupport P) (pauliSupport R)) :
    Commute (pauliOp P) (pauliOp R) := by
  unfold Commute SemiconjBy
  simp only [pauliOp, tensorOp_mul]
  congr 1
  funext q
  by_cases hp : P q = 0
  · simp [hp, PL_pauli1_zero]
  · have hr : R q = 0 := by
      by_contra hr
      exact Finset.disjoint_left.1 h (show q ∈ pauliSupport P by simp [pauliSupport, hp])
        (show q ∈ pauliSupport R by simp [pauliSupport, hr])
    simp [hr, PL_pauli1_zero]
theorem pauliOp_ne_zero (P : PauliWord Q) : pauliOp P ≠ 0 := by
  intro h
  have h1 := pauliOp_mul_self P
  rw [h, zero_mul] at h1
  have := congrFun (congrFun h1 (fun _ => false)) (fun _ => false)
  simp at this
theorem trace_pauliOp (P : PauliWord Q) :
    (pauliOp P).trace = if pauliSupport P = ∅ then (2 : ℂ) ^ Fintype.card Q else 0 := by
  classical
  simp only [pauliOp, trace_tensorOp, trace_pauli1]
  by_cases h : pauliSupport P = ∅
  · rw [if_pos h]
    have : ∀ q, P q = 0 := by
      intro q; by_contra hq
      have : q ∈ pauliSupport P := by simp [pauliSupport, hq]
      rw [h] at this; simp at this
    simp [this, Finset.prod_const, Finset.card_univ]
  · rw [if_neg h]
    obtain ⟨q, hq⟩ := Finset.nonempty_iff_ne_empty.2 h
    have : P q ≠ 0 := by simpa [pauliSupport] using hq
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [this])
theorem antiGraph_le_overlapGraph {V : Type} (H : PauliHamiltonian Q V) :
    antiGraph H ≤ overlapGraph H := by
  intro i j hij
  refine ⟨hij.1, fun hd => ?_⟩
  have hc := pauliOp_commute_of_disjoint _ _ hd
  have h2 := hij.2
  rw [hc.eq] at h2
  set X := pauliOp (H.term j) * pauliOp (H.term i)
  have hX : X = 0 := by
    have : (2 : ℂ) • X = 0 := by
      rw [two_smul]; nth_rewrite 1 [h2]; simp
    exact (smul_eq_zero.1 this).resolve_left (by norm_num)
  have hinv : X * (pauliOp (H.term i) * pauliOp (H.term j)) = 1 := by
    simp only [X, mul_assoc]
    rw [← mul_assoc (pauliOp (H.term i)), pauliOp_mul_self, one_mul, pauliOp_mul_self]
  rw [hX, zero_mul] at hinv
  have := congrFun (congrFun hinv (fun _ => false)) (fun _ => false)
  simp at this
def pauliLetterMul (a b : Fin 4) : Fin 4 :=
  if a = 0 then b else if b = 0 then a else if a = b then 0 else 6 - a - b
def pauliWordMul (P R : PauliWord Q) : PauliWord Q := fun q => pauliLetterMul (P q) (R q)
theorem PL_pauli1_mul (a b : Fin 4) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ pauli1 a * pauli1 b = c • pauli1 (pauliLetterMul a b) := by
  fin_cases a <;> fin_cases b <;>
  first
  | (refine ⟨1, by simp, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
      (simp +decide [pauliLetterMul, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
        Matrix.mul_apply]; done))
  | (refine ⟨Complex.I, by simp, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
      (simp +decide [pauliLetterMul, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
        Matrix.mul_apply]; done))
  | (refine ⟨-Complex.I, by simp, ?_⟩; ext i j; fin_cases i <;> fin_cases j <;>
      (simp +decide [pauliLetterMul, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
        Matrix.mul_apply]; done))
theorem pauliOp_mul (P R : PauliWord Q) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ pauliOp P * pauliOp R = c • pauliOp (pauliWordMul P R) := by
  choose c hc1 hc2 using fun q => PL_pauli1_mul (P q) (R q)
  refine ⟨∏ q, c q, by simp [norm_prod, hc1], ?_⟩
  simp only [pauliOp, tensorOp_mul, hc2, PL_tensorOp_smul, pauliWordMul]
theorem pauliSupport_pauliWordMul_subset (P R : PauliWord Q) :
    pauliSupport (pauliWordMul P R) ⊆ pauliSupport P ∪ pauliSupport R := by
  intro q hq
  have hq' : pauliLetterMul (P q) (R q) ≠ 0 := (PL_mem_pauliSupport _ q).1 hq
  simp only [Finset.mem_union, PL_mem_pauliSupport]
  by_contra h
  push Not at h
  exact hq' (by simp [pauliLetterMul, h.1, h.2])
end PauliOp
theorem PL_trace_pauli1_mul (a b : Fin 4) :
    (pauli1 a * pauli1 b).trace = if a = b then 2 else 0 := by
  fin_cases a <;> fin_cases b <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ, Matrix.trace,
      Matrix.mul_apply] <;> norm_num
theorem PL_single_complete (d c a b : Bool) :
    ∑ x : Fin 4, star (pauli1 x d c) * pauli1 x a b = if d = a ∧ c = b then 2 else 0 := by
  cases d <;> cases c <;> cases a <;> cases b <;>
    simp [Fin.sum_univ_four, pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ] <;>
    norm_num
section Coeff
variable {Q : Type} [Fintype Q]
theorem PL_sum_pauli (d c a b : Q → Bool) :
    ∑ P : PauliWord Q, star (pauliOp P d c) * pauliOp P a b =
      if d = a ∧ c = b then (2 : ℂ) ^ Fintype.card Q else 0 := by
  have h1 : ∀ P : PauliWord Q, star (pauliOp P d c) * pauliOp P a b =
      ∏ q, (star (pauli1 (P q) (d q) (c q)) * pauli1 (P q) (a q) (b q)) := by
    intro P
    simp only [pauliOp, tensorOp, star_prod, Finset.prod_mul_distrib]
  simp only [h1]
  rw [← Fintype.prod_sum (fun q (x : Fin 4) => star (pauli1 x (d q) (c q)) * pauli1 x (a q) (b q))]
  simp only [PL_single_complete]
  by_cases h : d = a ∧ c = b
  · rw [if_pos h]
    obtain ⟨rfl, rfl⟩ := h
    simp [Finset.prod_const, Finset.card_univ]
  · rw [if_neg h]
    have : ∃ q, ¬ (d q = a q ∧ c q = b q) := by
      by_contra hc
      push Not at hc
      exact h ⟨funext fun q => (hc q).1, funext fun q => (hc q).2⟩
    obtain ⟨q, hq⟩ := this
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq])
theorem pauliCoeff_pauliOp (P R : PauliWord Q) :
    pauliCoeff (pauliOp P) R = if P = R then 1 else 0 := by
  unfold pauliCoeff normalizedTrace
  rw [(pauliOp_isHermitian R).eq]
  simp only [pauliOp, tensorOp_mul, trace_tensorOp, PL_trace_pauli1_mul]
  by_cases h : P = R
  · subst h; simp [Finset.prod_const, Finset.card_univ]
  · rw [if_neg h]
    have : ∃ q, R q ≠ P q := by
      by_contra hc; push Not at hc; exact h (funext fun q => (hc q).symm)
    obtain ⟨q, hq⟩ := this
    rw [Finset.prod_eq_zero (Finset.mem_univ q) (by simp [hq]), mul_zero]
theorem pauliCoeff_add (M N : Op Q) (P : PauliWord Q) :
    pauliCoeff (M + N) P = pauliCoeff M P + pauliCoeff N P := by
  simp [pauliCoeff, normalizedTrace, Matrix.mul_add, Matrix.trace_add, mul_add]
theorem pauliCoeff_smul (c : ℂ) (M : Op Q) (P : PauliWord Q) :
    pauliCoeff (c • M) P = c * pauliCoeff M P := by
  simp only [pauliCoeff, normalizedTrace, Matrix.mul_smul, Matrix.trace_smul, smul_eq_mul]
  ring
theorem pauliCoeff_sum {ι : Type} (s : Finset ι) (f : ι → Op Q) (P : PauliWord Q) :
    pauliCoeff (∑ i ∈ s, f i) P = ∑ i ∈ s, pauliCoeff (f i) P := by
  simp only [pauliCoeff, normalizedTrace, Matrix.mul_sum, Matrix.trace_sum, Finset.mul_sum]
theorem pauliCoeff_one (P : PauliWord Q) :
    pauliCoeff (1 : Op Q) P = if pauliSupport P = ∅ then 1 else 0 := by
  unfold pauliCoeff normalizedTrace
  rw [mul_one, (pauliOp_isHermitian P).eq, trace_pauliOp]
  split_ifs <;> simp
theorem pauli_expansion (M : Op Q) : M = ∑ P, pauliCoeff M P • pauliOp P := by
  ext a b
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, pauliCoeff, normalizedTrace,
    Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.conjTranspose_apply]
  set k : ℂ := (2 : ℂ) ^ Fintype.card Q
  have hk : k ≠ 0 := pow_ne_zero _ (by norm_num)
  calc M a b = ∑ i, ∑ j, k⁻¹ * M j i * (if j = a ∧ i = b then k else 0) := by
        rw [Finset.sum_eq_single b, Finset.sum_eq_single a]
        · simp only [and_self, if_true]; field_simp
        · intro j _ hj; simp [hj]
        · simp
        · intro i _ hi; refine Finset.sum_eq_zero (fun j _ => ?_); simp [hi]
        · simp
    _ = ∑ i, ∑ j, ∑ P : PauliWord Q, k⁻¹ * M j i * (star (pauliOp P j i) * pauliOp P a b) := by
        refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
        rw [← Finset.mul_sum, PL_sum_pauli]
    _ = ∑ P : PauliWord Q, ∑ i, ∑ j, k⁻¹ * M j i * (star (pauliOp P j i) * pauliOp P a b) := by
        conv_rhs => rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_comm]
    _ = _ := by
        refine Finset.sum_congr rfl (fun P _ => ?_)
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun i _ => ?_)
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl (fun j _ => ?_)
        ring
theorem pauli_ext {M N : Op Q} (h : ∀ P, pauliCoeff M P = pauliCoeff N P) : M = N := by
  rw [pauli_expansion M, pauli_expansion N]
  simp only [h]
theorem pauliCoeff_conj_of_isHermitian {M : Op Q} (hM : M.IsHermitian) (P : PauliWord Q) :
    star (pauliCoeff M P) = pauliCoeff M P := by
  unfold pauliCoeff normalizedTrace
  rw [star_mul', ← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, hM.eq,
    Matrix.conjTranspose_conjTranspose, Matrix.trace_mul_comm, (pauliOp_isHermitian P).eq]
  congr 1
  simp
theorem continuous_pauliCoeff (P : PauliWord Q) : Continuous (fun M : Op Q => pauliCoeff M P) := by
  unfold pauliCoeff normalizedTrace
  exact continuous_const.mul (Continuous.matrix_trace (continuous_const.matrix_mul continuous_id))
end Coeff
section Norm
variable {Q : Type} [Fintype Q]
theorem pauliNorm_nonneg (M : Op Q) : 0 ≤ pauliNorm M :=
  Finset.sum_nonneg (fun _ _ => norm_nonneg _)
theorem pauliNorm_zero : pauliNorm (0 : Op Q) = 0 := by
  have : ∀ P : PauliWord Q, pauliCoeff (0 : Op Q) P = 0 := by
    intro P; simpa using pauliCoeff_smul 0 (0 : Op Q) P
  simp [pauliNorm, this]
theorem pauliNorm_add_le (M N : Op Q) : pauliNorm (M + N) ≤ pauliNorm M + pauliNorm N := by
  unfold pauliNorm
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_le_sum (fun P _ => ?_)
  rw [pauliCoeff_add]
  exact norm_add_le _ _
theorem pauliNorm_smul (c : ℂ) (M : Op Q) : pauliNorm (c • M) = ‖c‖ * pauliNorm M := by
  unfold pauliNorm
  rw [Finset.mul_sum]
  simp [pauliCoeff_smul]
theorem pauliNorm_neg (M : Op Q) : pauliNorm (-M) = pauliNorm M := by
  rw [show -M = (-1 : ℂ) • M by simp, pauliNorm_smul]
  simp
theorem pauliNorm_sub_le (M N : Op Q) : pauliNorm (M - N) ≤ pauliNorm M + pauliNorm N := by
  rw [sub_eq_add_neg]
  calc pauliNorm (M + -N) ≤ pauliNorm M + pauliNorm (-N) := pauliNorm_add_le _ _
    _ = _ := by rw [pauliNorm_neg]
theorem pauliNorm_sum_le {ι : Type} (s : Finset ι) (f : ι → Op Q) :
    pauliNorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, pauliNorm (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pauliNorm_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (pauliNorm_add_le _ _).trans (add_le_add_right ih _)
theorem pauliNorm_pauliOp (P : PauliWord Q) : pauliNorm (pauliOp P) = 1 := by
  unfold pauliNorm
  simp only [pauliCoeff_pauliOp]
  rw [Finset.sum_eq_single P]
  · simp
  · intro R _ h; simp [Ne.symm h]
  · simp
theorem pauliNorm_one : pauliNorm (1 : Op Q) = 1 := by
  have : (1 : Op Q) = pauliOp (fun _ => 0) := by
    simp only [pauliOp, PL_pauli1_zero, tensorOp_one]
  rw [this, pauliNorm_pauliOp]
theorem PL_pauliNorm_pauliOp_mul (P R : PauliWord Q) :
    pauliNorm (pauliOp P * pauliOp R) = 1 := by
  obtain ⟨c, hc, h⟩ := pauliOp_mul P R
  rw [h, pauliNorm_smul, hc, pauliNorm_pauliOp, one_mul]
theorem pauliNorm_mul_le (M N : Op Q) : pauliNorm (M * N) ≤ pauliNorm M * pauliNorm N := by
  have hMN : M * N = ∑ P, ∑ R, (pauliCoeff M P * pauliCoeff N R) • (pauliOp P * pauliOp R) := by
    conv_lhs => rw [pauli_expansion M, pauli_expansion N]
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl (fun P _ => ?_)
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl (fun R _ => ?_)
    rw [smul_mul_smul_comm]
  rw [hMN]
  refine (pauliNorm_sum_le _ _).trans ?_
  unfold pauliNorm
  rw [Finset.sum_mul]
  refine Finset.sum_le_sum (fun P _ => ?_)
  refine (pauliNorm_sum_le _ _).trans ?_
  rw [Finset.mul_sum]
  refine le_of_eq (Finset.sum_congr rfl (fun R _ => ?_))
  rw [pauliNorm_smul, PL_pauliNorm_pauliOp_mul, norm_mul, mul_one]
theorem continuous_pauliNorm : Continuous (pauliNorm : Op Q → ℝ) := by
  unfold pauliNorm
  exact continuous_finsetSum _ (fun P _ => (continuous_pauliCoeff P).norm)
theorem pauliNorm_list_prod_le (l : List (Op Q)) :
    pauliNorm l.prod ≤ (l.map pauliNorm).prod := by
  induction l with
  | nil => simp [pauliNorm_one]
  | cons M l ih =>
    simp only [List.prod_cons, List.map_cons]
    exact (pauliNorm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_left ih (pauliNorm_nonneg _))
theorem pauliNorm_signedOp (S : SignedPauli Q) : pauliNorm (signedOp S) = 1 := by
  unfold signedOp
  rw [pauliNorm_smul, pauliNorm_pauliOp]
  split_ifs <;> simp
theorem signedOp_mul_self (S : SignedPauli Q) : signedOp S * signedOp S = 1 := by
  unfold signedOp
  rw [smul_mul_smul_comm, pauliOp_mul_self]
  split_ifs <;> simp
end Norm
end SharpPauliEntanglement.Exact


