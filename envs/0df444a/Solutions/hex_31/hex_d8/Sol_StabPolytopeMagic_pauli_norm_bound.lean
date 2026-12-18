-- Prove2me | solution 1 for StabPolytopeMagic.pauli_norm_bound
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-17T21:50:32.177394+00:00
-- url     : https://prove2.me/submissions/80ca9d5c-d829-4f15-b4da-896b2e1559e7

import Definitions.hex_b0.hex_49.Def_StabPolytopeMagic_StabilizerPolytope

set_option autoImplicit false

open StabPolytopeMagic
open MeasureTheory Filter Topology Matrix

set_option linter.unusedSimpArgs false
set_option linter.unreachableTactic false
set_option linter.unusedTactic false
set_option linter.unusedVariables false
set_option linter.unnecessarySeqFocus false
set_option linter.unusedSectionVars false
set_option linter.deprecated false

namespace PNB

open QAlgorithms QAlgorithms.Stabilizer

/-! ## One-qubit Paulis -/

theorem pmat_herm (p : Pauli) : (p.mat)ᴴ = p.mat := by
  cases p <;> (ext a b; cases a <;> cases b <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.conjTranspose_apply, Matrix.one_apply])

/-- `i^x` for `x ∈ ZMod 4` -/
noncomputable def ipow (x : ZMod 4) : ℂ := Complex.I ^ x.val

theorem I_pow_mod (m : ℕ) : Complex.I ^ m = Complex.I ^ (m % 4) := by
  conv_lhs => rw [← Nat.div_add_mod m 4, pow_add, pow_mul, Complex.I_pow_four, one_pow, one_mul]

theorem ipow_add (x y : ZMod 4) : ipow (x + y) = ipow x * ipow y := by
  unfold ipow
  rw [ZMod.val_add, ← pow_add, I_pow_mod (x.val + y.val)]

theorem ipow_zero : ipow 0 = 1 := by simp [ipow]

theorem ipow_sum {ι : Type*} (s : Finset ι) (f : ι → ZMod 4) :
    ipow (∑ i ∈ s, f i) = ∏ i ∈ s, ipow (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [ipow_zero]
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.prod_insert ha, ipow_add, ih]

theorem ipow_norm (x : ZMod 4) : ‖ipow x‖ = 1 := by
  simp [ipow]

theorem ipow_ne_zero (x : ZMod 4) : ipow x ≠ 0 := by
  intro h; have := ipow_norm x; rw [h, norm_zero] at this; norm_num at this

theorem pmat_mul (p q : Pauli) :
    p.mat * q.mat = ipow (Pauli.mul p q).1 • (Pauli.mul p q).2.mat := by
  have h1 : (1 : ZMod 4).val = 1 := rfl
  have h3 : (3 : ZMod 4).val = 3 := rfl
  have hI3 : Complex.I ^ 3 = -Complex.I := by
    rw [pow_succ, pow_two, Complex.I_mul_I]; ring
  cases p <;> cases q <;> (ext a b; cases a <;> cases b <;>
    simp [Pauli.mat, Pauli.mul, ipow, pauliX, pauliY, pauliZ, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_bool, h1, h3, hI3]) <;> (try norm_num) <;> (try ring_nf) <;>
      (try simp [Complex.I_sq]) <;> (try norm_num)

theorem pmat_trace_mul (p q : Pauli) : trace (p.mat * q.mat) = if p = q then 2 else 0 := by
  cases p <;> cases q <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.trace, Matrix.mul_apply, Matrix.one_apply,
      Fintype.sum_bool] <;> (try norm_num)

theorem pmat_swap (a b c d : Bool) :
    ∑ p : Pauli, p.mat a b * p.mat c d = if a = d ∧ b = c then 2 else 0 := by
  have hsum : ∀ f : Pauli → ℂ, ∑ p : Pauli, f p = f .I + f .X + f .Y + f .Z := by
    intro f
    have : (Finset.univ : Finset Pauli) = {Pauli.I, Pauli.X, Pauli.Y, Pauli.Z} := by
      ext p; cases p <;> simp
    rw [this]
    simp [Finset.sum_insert, add_assoc]
  rw [hsum]
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [Pauli.mat, pauliX, pauliY, pauliZ, Matrix.one_apply] <;> (try ring_nf) <;>
    (try simp [Complex.I_sq]) <;> (try norm_num)

/-! ## Pauli strings -/

variable {n : ℕ}

theorem pauli_apply (σ : Fin n → Pauli) (y z : Qubits n) :
    pauli σ y z = ∏ q, (σ q).mat (y q) (z q) := by
  simp [pauli, pauliOps, PauliString.toMatrix]

theorem toMatrix_apply (P : PauliString n) (y z : Qubits n) :
    P.toMatrix y z = ipow P.phase * ∏ q, (P.ops q).mat (y q) (z q) := by
  simp [PauliString.toMatrix, ipow]

theorem toMatrix_eq (P : PauliString n) : P.toMatrix = ipow P.phase • pauli P.ops := by
  ext y z
  rw [toMatrix_apply, Matrix.smul_apply, pauli_apply, smul_eq_mul]

theorem complete (y z u v : Qubits n) :
    ∑ σ : Fin n → Pauli, pauli σ y z * pauli σ u v = if y = v ∧ z = u then (2 : ℂ) ^ n else 0 := by
  simp only [pauli_apply]
  have : ∀ σ : Fin n → Pauli, (∏ q, (σ q).mat (y q) (z q)) * ∏ q, (σ q).mat (u q) (v q) =
      ∏ q, ((σ q).mat (y q) (z q) * (σ q).mat (u q) (v q)) := fun σ => by
    rw [Finset.prod_mul_distrib]
  rw [Finset.sum_congr rfl fun σ _ => this σ]
  rw [← Fintype.prod_sum (fun q (p : Pauli) => p.mat (y q) (z q) * p.mat (u q) (v q))]
  simp only [pmat_swap]
  rw [Finset.prod_ite_zero]
  by_cases h : y = v ∧ z = u
  · obtain ⟨rfl, rfl⟩ := h
    simp
  · rw [if_neg, if_neg h]
    intro hh
    apply h
    exact ⟨funext fun q => (hh q (Finset.mem_univ q)).1, funext fun q => (hh q (Finset.mem_univ q)).2⟩

theorem parseval (A B : Mat n) :
    ∑ σ : Fin n → Pauli, trace (pauli σ * A) * trace (pauli σ * B) = (2 : ℂ) ^ n * trace (A * B) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply]
  have e1 : ∀ σ : Fin n → Pauli,
      (∑ y, ∑ z, pauli σ y z * A z y) * (∑ u, ∑ v, pauli σ u v * B v u) =
      ∑ y, ∑ z, ∑ u, ∑ v, (pauli σ y z * pauli σ u v) * (A z y * B v u) := by
    intro σ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun y _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    ring
  rw [Finset.sum_congr rfl fun σ _ => e1 σ]
  rw [Finset.sum_comm]
  have e2 : ∀ y : Qubits n, ∑ σ : Fin n → Pauli, ∑ z, ∑ u, ∑ v,
      (pauli σ y z * pauli σ u v) * (A z y * B v u) = (2 : ℂ) ^ n * ∑ z, A z y * B y z := by
    intro y
    rw [Finset.sum_comm]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun z _ => ?_
    rw [Finset.sum_comm]
    rw [Finset.sum_eq_single z]
    · rw [Finset.sum_comm]
      rw [Finset.sum_eq_single y]
      · rw [← Finset.sum_mul, complete]
        simp
      · intro v _ hv
        rw [← Finset.sum_mul, complete, if_neg (by tauto), zero_mul]
      · intro h; exact absurd (Finset.mem_univ _) h
    · intro u _ hu
      rw [Finset.sum_comm]
      apply Finset.sum_eq_zero
      intro v _
      rw [← Finset.sum_mul, complete, if_neg (by tauto), zero_mul]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [Finset.sum_congr rfl fun y _ => e2 y, ← Finset.mul_sum, Finset.sum_comm]

theorem toMatrix_mul (P Q : PauliString n) : P.toMatrix * Q.toMatrix = (P.mul Q).toMatrix := by
  ext y w
  rw [Matrix.mul_apply, toMatrix_apply]
  simp only [toMatrix_apply]
  have e : ∀ z : Qubits n, ipow P.phase * (∏ q, (P.ops q).mat (y q) (z q)) *
      (ipow Q.phase * ∏ q, (Q.ops q).mat (z q) (w q)) =
      ipow P.phase * ipow Q.phase * ∏ q, ((P.ops q).mat (y q) (z q) * (Q.ops q).mat (z q) (w q)) := by
    intro z; rw [Finset.prod_mul_distrib]; ring
  rw [Finset.sum_congr rfl fun z _ => e z, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun q (c : Bool) => (P.ops q).mat (y q) c * (Q.ops q).mat c (w q))]
  have e2 : ∀ q, ∑ c : Bool, (P.ops q).mat (y q) c * (Q.ops q).mat c (w q) =
      ipow (Pauli.mul (P.ops q) (Q.ops q)).1 * (Pauli.mul (P.ops q) (Q.ops q)).2.mat (y q) (w q) := by
    intro q
    have := congrArg (fun M => M (y q) (w q)) (pmat_mul (P.ops q) (Q.ops q))
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul] at this
    exact this
  simp only [e2]
  rw [Finset.prod_mul_distrib, PauliString.mul, ipow_add, ipow_add, ipow_sum]
  ring

theorem pauli_herm (σ : Fin n → Pauli) : (pauli σ)ᴴ = pauli σ := by
  ext y z
  rw [Matrix.conjTranspose_apply, pauli_apply, pauli_apply, star_prod]
  refine Finset.prod_congr rfl fun q _ => ?_
  have := congrArg (fun M => M (y q) (z q)) (pmat_herm (σ q))
  simp only [Matrix.conjTranspose_apply] at this
  exact this

theorem star_ipow (x : ZMod 4) : star (ipow x) = ipow (-x) := by
  have h1 : star (ipow x) * ipow x = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, ipow_norm]
    norm_num
  have h2 : ipow x * ipow (-x) = 1 := by
    rw [← ipow_add, add_neg_cancel, ipow_zero]
  calc star (ipow x) = star (ipow x) * (ipow x * ipow (-x)) := by rw [h2, mul_one]
    _ = ipow (-x) := by rw [← mul_assoc, h1, one_mul]

theorem toMatrix_conjTranspose (P : PauliString n) :
    (P.toMatrix)ᴴ = (⟨-P.phase, P.ops⟩ : PauliString n).toMatrix := by
  rw [toMatrix_eq, toMatrix_eq, Matrix.conjTranspose_smul, pauli_herm, star_ipow]

theorem toMatrix_one : (⟨0, fun _ => Pauli.I⟩ : PauliString n).toMatrix = 1 := by
  ext y z
  rw [toMatrix_apply, ipow_zero, one_mul]
  simp only [Pauli.mat, Matrix.one_apply]
  rw [Finset.prod_boole]
  by_cases h : y = z
  · subst h; simp
  · rw [if_neg, if_neg h]
    intro hh; apply h; funext q; exact hh q (Finset.mem_univ q)

theorem mem_pauliGroup (U : Matrix.unitaryGroup (Qubits n) ℂ) (hU : U ∈ pauliGroup n) :
    ∃ P : PauliString n, (U : Matrix (Qubits n) (Qubits n) ℂ) = P.toMatrix := by
  unfold pauliGroup at hU
  induction hU using Subgroup.closure_induction with
  | mem x hx => exact hx
  | one => exact ⟨⟨0, fun _ => Pauli.I⟩, by rw [toMatrix_one]; rfl⟩
  | mul x y _ _ hx hy =>
    obtain ⟨P, hP⟩ := hx
    obtain ⟨Q, hQ⟩ := hy
    refine ⟨P.mul Q, ?_⟩
    rw [Submonoid.coe_mul, hP, hQ, toMatrix_mul]
  | inv x _ hx =>
    obtain ⟨P, hP⟩ := hx
    refine ⟨⟨-P.phase, P.ops⟩, ?_⟩
    rw [← toMatrix_conjTranspose, ← hP]
    rfl

/-! ## Pure states -/

theorem sum_normSq (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) :
    ∑ y, star (ψ y) * ψ y = 1 := by
  have h := EuclideanSpace.norm_eq ψ
  rw [hψ] at h
  have h2 : ∑ y, ‖ψ y‖ ^ 2 = 1 := by
    have h3 : Real.sqrt (∑ y, ‖ψ y‖ ^ 2) ^ 2 = 1 := by rw [← h]; norm_num
    rwa [Real.sq_sqrt (by positivity)] at h3
  have e : ∀ y, star (ψ y) * ψ y = ((‖ψ y‖ ^ 2 : ℝ) : ℂ) := by
    intro y
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  simp only [e]
  rw [← Complex.ofReal_sum, h2, Complex.ofReal_one]

theorem fix_trace (M : Matrix (Qubits n) (Qubits n) ℂ) (ψ : EuclideanSpace ℂ (Qubits n))
    (hψ : ‖ψ‖ = 1) (hM : act M ψ = ψ) : trace (M * pureDensity ψ) = 1 := by
  have hv : M.mulVec (WithLp.ofLp ψ) = WithLp.ofLp ψ := by
    have := congrArg WithLp.ofLp hM
    simpa [act] using this
  rw [← sum_normSq ψ hψ]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, pureDensity, Matrix.of_apply]
  refine Finset.sum_congr rfl fun y _ => ?_
  have hy := congrFun hv y
  simp only [Matrix.mulVec, dotProduct] at hy
  calc ∑ z, M y z * (ψ z * (starRingEnd ℂ) (ψ y))
      = (∑ z, M y z * ψ z) * (starRingEnd ℂ) (ψ y) := by
        rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun z _ => ?_; ring
    _ = star (ψ y) * ψ y := by
        have : (∑ z, M y z * ψ z) = ψ y := hy
        rw [this, mul_comm]; rfl

theorem pd_herm (ψ : EuclideanSpace ℂ (Qubits n)) : (pureDensity ψ)ᴴ = pureDensity ψ := by
  ext a b
  simp [pureDensity, Matrix.conjTranspose_apply, mul_comm]

theorem pd_mul_self (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) :
    pureDensity ψ * pureDensity ψ = pureDensity ψ := by
  ext a b
  simp only [Matrix.mul_apply, pureDensity, Matrix.of_apply]
  have := sum_normSq ψ hψ
  calc ∑ c, ψ a * (starRingEnd ℂ) (ψ c) * (ψ c * (starRingEnd ℂ) (ψ b))
      = ψ a * (∑ c, star (ψ c) * ψ c) * (starRingEnd ℂ) (ψ b) := by
        rw [Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun c _ => ?_
        simp only [Complex.star_def]; ring
    _ = ψ a * (starRingEnd ℂ) (ψ b) := by rw [this, mul_one]

theorem t_real (σ : Fin n → Pauli) (ψ : EuclideanSpace ℂ (Qubits n)) :
    star (trace (pauli σ * pureDensity ψ)) = trace (pauli σ * pureDensity ψ) := by
  rw [← Matrix.trace_conjTranspose, Matrix.conjTranspose_mul, pd_herm, pauli_herm,
    Matrix.trace_mul_comm]

theorem sum_t_sq (ψ : EuclideanSpace ℂ (Qubits n)) (hψ : ‖ψ‖ = 1) :
    ∑ σ : Fin n → Pauli, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 = (2 : ℝ) ^ n := by
  have h := parseval (pureDensity ψ) (pureDensity ψ)
  have htr : trace (pureDensity ψ) = 1 := by
    have := fix_trace 1 ψ hψ (by simp [act])
    rwa [Matrix.one_mul] at this
  rw [pd_mul_self ψ hψ, htr] at h
  have e : ∀ σ : Fin n → Pauli, ((‖trace (pauli σ * pureDensity ψ)‖ ^ 2 : ℝ) : ℂ) =
      trace (pauli σ * pureDensity ψ) * trace (pauli σ * pureDensity ψ) := by
    intro σ
    have ht := t_real σ ψ
    have e1 : trace (pauli σ * pureDensity ψ) * star (trace (pauli σ * pureDensity ψ)) =
        ((‖trace (pauli σ * pureDensity ψ)‖ ^ 2 : ℝ) : ℂ) := by
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [← e1, ht]
  have h2 : ((∑ σ : Fin n → Pauli, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 : ℝ) : ℂ) =
      ((2 : ℝ) ^ n : ℝ) := by
    rw [Complex.ofReal_sum]
    simp only [e]
    rw [h]; push_cast; ring
  exact_mod_cast h2

/-! ## Stabilizer states -/

theorem part1 (ψ : EuclideanSpace ℂ (Qubits n)) (hst : IsStabilizerState ψ) :
    (Finset.univ.filter fun σ : Fin n → Pauli => trace (pauli σ * pureDensity ψ) ≠ 0).card = 2 ^ n ∧
      ∀ σ : Fin n → Pauli, trace (pauli σ * pureDensity ψ) ≠ 0 →
        ‖trace (pauli σ * pureDensity ψ)‖ = 1 := by
  obtain ⟨hψ, S, hS, hcard, hfix⟩ := hst
  have htr1 : ∀ M ∈ S, trace ((M : Matrix (Qubits n) (Qubits n) ℂ) * pureDensity ψ) = 1 :=
    fun M hM => fix_trace _ ψ hψ (hfix M hM)
  have hrep : ∀ M ∈ S, ∃ P : PauliString n, (M : Matrix (Qubits n) (Qubits n) ℂ) = P.toMatrix :=
    fun M hM => mem_pauliGroup M (hS.1 hM)
  have hfin : Finite S := Nat.finite_of_card_ne_zero (by rw [hcard]; positivity)
  haveI : Fintype S := Fintype.ofFinite S
  let P : S → PauliString n := fun M => Classical.choose (hrep M.1 M.2)
  have hP : ∀ M : S, ((M.1 : Matrix.unitaryGroup (Qubits n) ℂ) : Matrix (Qubits n) (Qubits n) ℂ) =
      ipow (P M).phase • pauli (P M).ops := fun M => by
    rw [← toMatrix_eq]; exact Classical.choose_spec (hrep M.1 M.2)
  have ht_f : ∀ M : S, ipow (P M).phase * trace (pauli (P M).ops * pureDensity ψ) = 1 := by
    intro M
    have := htr1 M.1 M.2
    rw [hP M, Matrix.smul_mul, Matrix.trace_smul, smul_eq_mul] at this
    exact this
  have hnorm_f : ∀ M : S, ‖trace (pauli (P M).ops * pureDensity ψ)‖ = 1 := by
    intro M
    have := congrArg norm (ht_f M)
    rw [norm_mul, ipow_norm, one_mul, norm_one] at this
    exact this
  let f : S → (Fin n → Pauli) := fun M => (P M).ops
  have hinj : Function.Injective f := by
    intro M M' h
    have e1 := ht_f M
    have e2 := ht_f M'
    have h' : (P M).ops = (P M').ops := h
    rw [h'] at e1
    have ht0 : trace (pauli (P M').ops * pureDensity ψ) ≠ 0 := by
      intro h0; rw [h0, mul_zero] at e2; exact zero_ne_one e2
    have hab : ipow (P M).phase = ipow (P M').phase := mul_right_cancel₀ ht0 (e1.trans e2.symm)
    apply Subtype.ext
    apply Subtype.ext
    rw [hP M, hP M', h', hab]
  set I := Finset.univ.image f with hIdef
  have hIcard : I.card = 2 ^ n := by
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, ← Nat.card_eq_fintype_card, hcard]
  have hI1 : ∀ σ ∈ I, ‖trace (pauli σ * pureDensity ψ)‖ = 1 := by
    intro σ hσ
    obtain ⟨M, _, rfl⟩ := Finset.mem_image.mp hσ
    exact hnorm_f M
  have hzero : ∀ σ ∉ I, trace (pauli σ * pureDensity ψ) = 0 := by
    have hsum := sum_t_sq ψ hψ
    rw [← Finset.sum_add_sum_compl I] at hsum
    have hIs : ∑ σ ∈ I, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 = (2 : ℝ) ^ n := by
      rw [Finset.sum_congr rfl (fun σ hσ => by rw [hI1 σ hσ]), Finset.sum_const, hIcard]
      simp
    have h0 : ∑ σ ∈ Iᶜ, ‖trace (pauli σ * pureDensity ψ)‖ ^ 2 = 0 := by linarith
    intro σ hσ
    have := (Finset.sum_eq_zero_iff_of_nonneg (fun σ _ => sq_nonneg _)).mp h0 σ
      (Finset.mem_compl.mpr hσ)
    have : ‖trace (pauli σ * pureDensity ψ)‖ = 0 := by
      rcases (sq_eq_zero_iff.mp this) with h; exact h
    exact norm_eq_zero.mp this
  have hfilter : (Finset.univ.filter fun σ : Fin n → Pauli =>
      trace (pauli σ * pureDensity ψ) ≠ 0) = I := by
    ext σ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro h; by_contra hσ; exact h (hzero σ hσ)
    · intro hσ h0
      have := hI1 σ hσ
      rw [h0, norm_zero] at this
      exact zero_ne_one this
  refine ⟨by rw [hfilter, hIcard], fun σ hσ => hI1 σ ?_⟩
  rw [← hfilter]
  simpa using hσ

theorem part2 (ρ : Mat n) (hρ : ρ ∈ STAB n) : paulinorm n ρ ≤ 1 := by
  have hsub : pureStabStates n ⊆ {ρ | paulinorm n ρ ≤ 1} := by
    rintro Q ⟨ψ, hst, rfl⟩
    obtain ⟨hcard, hnorm⟩ := part1 ψ hst
    show paulinorm n (pureDensity ψ) ≤ 1
    unfold paulinorm
    have e : ∀ σ : Fin n → Pauli, ‖trace (pauli σ * pureDensity ψ)‖ =
        if trace (pauli σ * pureDensity ψ) ≠ 0 then 1 else 0 := by
      intro σ
      split_ifs with h
      · exact hnorm σ h
      · push_neg at h; rw [h, norm_zero]
    rw [Finset.sum_congr rfl fun σ _ => e σ, Finset.sum_boole, hcard]
    push_cast
    rw [one_div, inv_mul_cancel₀ (by positivity)]
  have hconv : Convex ℝ {ρ : Mat n | paulinorm n ρ ≤ 1} := by
    intro x hx y hy a b ha hb hab
    simp only [Set.mem_setOf_eq] at hx hy ⊢
    unfold paulinorm at *
    have hle : ∀ σ : Fin n → Pauli, ‖trace (pauli σ * (a • x + b • y))‖ ≤
        a * ‖trace (pauli σ * x)‖ + b * ‖trace (pauli σ * y)‖ := by
      intro σ
      rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_smul, Matrix.trace_add, Matrix.trace_smul,
        Matrix.trace_smul]
      calc ‖a • trace (pauli σ * x) + b • trace (pauli σ * y)‖
          ≤ ‖a • trace (pauli σ * x)‖ + ‖b • trace (pauli σ * y)‖ := norm_add_le _ _
        _ = a * ‖trace (pauli σ * x)‖ + b * ‖trace (pauli σ * y)‖ := by
          rw [norm_smul, norm_smul, Real.norm_of_nonneg ha, Real.norm_of_nonneg hb]
    have hd : (0 : ℝ) ≤ 1 / 2 ^ n := by positivity
    calc 1 / (2 : ℝ) ^ n * ∑ σ, ‖trace (pauli σ * (a • x + b • y))‖
        ≤ 1 / (2 : ℝ) ^ n * ∑ σ, (a * ‖trace (pauli σ * x)‖ + b * ‖trace (pauli σ * y)‖) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun σ _ => hle σ) hd
      _ = a * (1 / (2 : ℝ) ^ n * ∑ σ, ‖trace (pauli σ * x)‖) +
          b * (1 / (2 : ℝ) ^ n * ∑ σ, ‖trace (pauli σ * y)‖) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]; ring
      _ ≤ a * 1 + b * 1 := by
          apply add_le_add
          · exact mul_le_mul_of_nonneg_left hx ha
          · exact mul_le_mul_of_nonneg_left hy hb
      _ = 1 := by rw [mul_one, mul_one, hab]
  exact convexHull_min hsub hconv hρ

end PNB

/-- Pauli-norm bound on `STAB_n` (Sec. V), arXiv:2609.03944v3, p. 4. -/
theorem solution (n : ℕ) (hn : 1 ≤ n) :
    (∀ ψ : EuclideanSpace ℂ (QAlgorithms.Qubits n), QAlgorithms.IsStabilizerState ψ →
      (Finset.univ.filter fun σ : Fin n → PauliLabel =>
          trace (pauli σ * QAlgorithms.pureDensity ψ) ≠ 0).card = 2 ^ n ∧
      ∀ σ : Fin n → PauliLabel, trace (pauli σ * QAlgorithms.pureDensity ψ) ≠ 0 →
        ‖trace (pauli σ * QAlgorithms.pureDensity ψ)‖ = 1) ∧
    ∀ ρ ∈ STAB n, paulinorm n ρ ≤ 1 :=
  ⟨fun ψ hψ => PNB.part1 ψ hψ, fun ρ hρ => PNB.part2 ρ hρ⟩
