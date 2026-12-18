-- Prove2me | solution 1 for QThermalClassical.lemma_12
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T02:43:59.257176+00:00
-- url     : https://prove2.me/submissions/9b48abc7-a718-4a57-8ace-be1e47c91326

import Mathlib
import Definitions.hex_75.hex_04.Def_QThermalClassical_ham
import Definitions.hex_56.hex_5c.Def_QThermalClassical_restrictTouching
import Definitions.hex_73.hex_1b.Def_QThermalClassical_propagator
import Definitions.hex_60.hex_82.Def_QThermalClassical_HasStepExpect
import Definitions.hex_a6.hex_0d.Def_QThermalClassical_pinStep
import Definitions.hex_7a.hex_98.Def_QThermalClassical_IsHermitianMonomial

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false
set_option linter.unusedVariables false
set_option linter.style.longLine false

open QThermalClassical
open scoped Matrix ComplexOrder MatrixOrder

namespace T35

section Generic

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma tensorOp_mul (M N : Q → Matrix Bool Bool ℂ) :
    tensorOp M * tensorOp N = tensorOp (fun q => M q * N q) := by
  ext a b
  simp only [tensorOp, Matrix.mul_apply, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.prod_mul_distrib]

lemma tensorOp_one : tensorOp (fun _ : Q => (1 : Matrix Bool Bool ℂ)) = 1 := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.one_apply]
  by_cases h : a = b
  · subst h; simp
  · rw [if_neg h]
    obtain ⟨q, hq⟩ : ∃ q, a q ≠ b q := by
      by_contra hc
      exact h (funext fun q => by_contra fun hq => hc ⟨q, hq⟩)
    exact Finset.prod_eq_zero (Finset.mem_univ q) (by rw [if_neg hq])

lemma tensorOp_smul (c : Q → ℂ) (M : Q → Matrix Bool Bool ℂ) :
    tensorOp (fun q => c q • M q) = (∏ q, c q) • tensorOp M := by
  ext a b
  simp only [tensorOp, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.prod_mul_distrib]

lemma trace_tensorOp (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M).trace = ∏ q, (M q).trace := by
  simp only [Matrix.trace, Matrix.diag, tensorOp, Matrix.of_apply]
  rw [Finset.prod_univ_sum, Fintype.piFinset_univ]

lemma tensorOp_conjTranspose (M : Q → Matrix Bool Bool ℂ) :
    (tensorOp M)ᴴ = tensorOp (fun q => (M q)ᴴ) := by
  ext a b
  simp only [tensorOp, Matrix.conjTranspose_apply, Matrix.of_apply]
  rw [star_prod]

/-- The commutation sign of two single-qubit Paulis. -/
def sgn (a b : Fin 4) : ℂ := if a = 0 ∨ b = 0 ∨ a = b then 1 else -1

lemma pauli1_comm (a b : Fin 4) : pauli1 a * pauli1 b = sgn a b • (pauli1 b * pauli1 a) := by
  ext i j
  fin_cases a <;> fin_cases b <;> cases i <;> cases j <;>
    simp [pauli1, sgn, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool]

lemma pauli1_sq (a : Fin 4) : pauli1 a * pauli1 a = 1 := by
  ext i j
  fin_cases a <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ,
      Matrix.mul_apply, Fintype.sum_bool]

lemma pauli1_herm (a : Fin 4) : (pauli1 a)ᴴ = pauli1 a := by
  ext i j
  fin_cases a <;> cases i <;> cases j <;>
    simp [pauli1, QAlgorithms.pauliX, QAlgorithms.pauliY, QAlgorithms.pauliZ]

lemma pauliOp_mul_comm (P P' : PauliWord Q) :
    pauliOp P * pauliOp P' = (∏ q, sgn (P q) (P' q)) • (pauliOp P' * pauliOp P) := by
  unfold pauliOp
  rw [tensorOp_mul, tensorOp_mul, ← tensorOp_smul]
  congr 1
  funext q
  exact pauli1_comm _ _

lemma pauliOp_sq (P : PauliWord Q) : pauliOp P * pauliOp P = 1 := by
  unfold pauliOp
  rw [tensorOp_mul]
  simp only [pauli1_sq]
  exact tensorOp_one

lemma pauliOp_herm (P : PauliWord Q) : (pauliOp P)ᴴ = pauliOp P := by
  unfold pauliOp
  rw [tensorOp_conjTranspose]
  simp only [pauli1_herm]

lemma pauliOp_commute (P P' : PauliWord Q) (h : ∀ q, sgn (P q) (P' q) = 1) :
    Commute (pauliOp P) (pauliOp P') := by
  unfold Commute SemiconjBy
  rw [pauliOp_mul_comm]
  simp [h]

lemma pauliOp_anticomm (P P' : PauliWord Q) (q₀ : Q) (h0 : sgn (P q₀) (P' q₀) = -1)
    (h : ∀ q, q ≠ q₀ → sgn (P q) (P' q) = 1) :
    pauliOp P * pauliOp P' = -(pauliOp P' * pauliOp P) := by
  rw [pauliOp_mul_comm, Finset.prod_eq_single q₀ (fun q _ hq => h q hq) (by simp), h0, neg_one_smul]

lemma sgn_zero_left (b : Fin 4) : sgn 0 b = 1 := by simp [sgn]
lemma sgn_zero_right (a : Fin 4) : sgn a 0 = 1 := by simp [sgn]
lemma sgn_self (a : Fin 4) : sgn a a = 1 := by simp [sgn]

end Generic
end T35

namespace T35

section MoreGeneric

variable {ι : Type} [Fintype ι] [DecidableEq ι]

lemma commute_exp {A X : Matrix ι ι ℂ} (h : Commute A X) : Commute A (NormedSpace.exp X) :=
  open scoped Matrix.Norms.Operator in h.exp_right

lemma exp_mul_exp_neg (X : Matrix ι ι ℂ) : NormedSpace.exp X * NormedSpace.exp (-X) = 1 := by
  rw [← Matrix.exp_add_of_commute X (-X) ((Commute.refl X).neg_right), add_neg_cancel,
    NormedSpace.exp_zero]

end MoreGeneric

end T35

namespace L12

section Sums

lemma hasSum_scalar_prod {x y : ℕ → ℂ} {X Y : ℂ} (hx : HasSum x X) (hy : HasSum y Y) :
    HasSum (fun t : ℕ × ℕ => x t.1 * y t.2) (X * Y) :=
  hx.mul hy (summable_mul_of_summable_norm (summable_norm_iff.mpr hx.summable)
    (summable_norm_iff.mpr hy.summable))

lemma hasSum_entry {ι : Type} {a : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ} (ha : HasSum a A)
    (i j : ι) : HasSum (fun t => a t i j) (A i j) :=
  Pi.hasSum.mp (Pi.hasSum.mp ha i) j

lemma hasSum_of_entry {ι : Type} {a : ℕ × ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ}
    (h : ∀ i j, HasSum (fun t => a t i j) (A i j)) : HasSum a A :=
  Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => h i j

lemma hasSum_of_entry' {ι : Type} {a : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ}
    (h : ∀ i j, HasSum (fun t => a t i j) (A i j)) : HasSum a A :=
  Pi.hasSum.mpr fun i => Pi.hasSum.mpr fun j => h i j

lemma hasSum_mat_prod {ι : Type} [Fintype ι] {a b : ℕ → Matrix ι ι ℂ} {A B : Matrix ι ι ℂ}
    (ha : HasSum a A) (hb : HasSum b B) : HasSum (fun t : ℕ × ℕ => a t.1 * b t.2) (A * B) := by
  refine hasSum_of_entry fun i j => ?_
  have h := hasSum_sum (s := Finset.univ) (f := fun k (t : ℕ × ℕ) => a t.1 i k * b t.2 k j)
    (a := fun k => A i k * B k j)
    (fun k _ => hasSum_scalar_prod (x := fun t => a t i k) (y := fun t => b t k j)
      (hasSum_entry ha i k) (hasSum_entry hb k j))
  simpa only [Matrix.mul_apply] using h

lemma hasSum_conjTranspose {ι : Type} {a : ℕ → Matrix ι ι ℂ} {A : Matrix ι ι ℂ}
    (ha : HasSum a A) : HasSum (fun t => (a t)ᴴ) Aᴴ := by
  refine hasSum_of_entry' fun i j => ?_
  simp only [Matrix.conjTranspose_apply]
  exact (hasSum_entry ha j i).star

end Sums

end L12

namespace L12

section Step

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma bilin_expand {n₁ n₂ : ℕ} (w₁ w₂ : ℝ) (q₁ : Fin n₁ → ℝ) (q₂ : Fin n₂ → ℝ)
    (f : Fin n₁ → Op Q) (g : Fin n₂ → Op Q) (M : Op Q) :
    (w₁ * w₂) • ∑ j₁, ∑ j₂, (q₁ j₁ * q₂ j₂) • (f j₁ * M * g j₂) =
      (w₁ • ∑ j₁, q₁ j₁ • f j₁) * M * (w₂ • ∑ j₂, q₂ j₂ • g j₂) := by
  have hL : (w₁ * w₂) • ∑ j₁, ∑ j₂, (q₁ j₁ * q₂ j₂) • (f j₁ * M * g j₂) =
      ∑ j₁, ∑ j₂, ((w₁ * q₁ j₁) * (w₂ * q₂ j₂)) • (f j₁ * M * g j₂) := by
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [smul_smul]; congr 1; ring
  have hR : (w₁ • ∑ j₁, q₁ j₁ • f j₁) * M * (w₂ • ∑ j₂, q₂ j₂ • g j₂) =
      ∑ j₁, ∑ j₂, ((w₁ * q₁ j₁) * (w₂ * q₂ j₂)) • (f j₁ * M * g j₂) := by
    rw [Finset.smul_sum, Finset.smul_sum, Finset.sum_mul, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j₁ _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j₂ _ => ?_
    rw [smul_smul, smul_smul, Matrix.smul_mul, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [hL, hR]

lemma conj_real_sum {n : ℕ} (w : ℝ) (q : Fin n → ℝ) (f : Fin n → Op Q) :
    ((w • ∑ j, q j • f j : Op Q))ᴴ = (w • ∑ j, q j • (f j)ᴴ : Op Q) := by
  rw [Matrix.conjTranspose_smul, Matrix.conjTranspose_sum]
  simp only [Matrix.conjTranspose_smul, star_trivial]

lemma stepExpect (q : ℝ) (σ₁ σ₂ : Sampler Q) (U : Outcome Q → Op Q) (P Y L Rt : Op Q)
    (h₁ : σ₁.HasExpect U P) (h₂ : σ₂.HasExpect U P)
    (F : Outcome Q → Outcome Q → Fin 7 → Op Q)
    (hF : ∀ o₁ o₂, ∑ J, pJ q J • F o₁ o₂ J =
      L * ((1 / 2 : ℂ) • ((U o₁)ᴴ * Y * U o₂) + (1 / 2 : ℂ) • ((U o₂)ᴴ * Y * U o₁)) * Rt) :
    HasStepExpect q σ₁ σ₂ F (L * (Pᴴ * Y * P) * Rt) := by
  unfold HasStepExpect
  obtain ⟨a₁, ha₁⟩ : ∃ a : ℕ → Op Q, a = fun t => σ₁.w t • ∑ j, σ₁.q t j • U (σ₁.o t j) := ⟨_, rfl⟩
  obtain ⟨a₂, ha₂⟩ : ∃ a : ℕ → Op Q, a = fun t => σ₂.w t • ∑ j, σ₂.q t j • U (σ₂.o t j) := ⟨_, rfl⟩
  have h₁' : HasSum a₁ P := by rw [ha₁]; exact h₁
  have h₂' : HasSum a₂ P := by rw [ha₂]; exact h₂
  have key : ∀ t : ℕ × ℕ, (σ₁.w t.1 * σ₂.w t.2) • ∑ j₁, ∑ j₂, (σ₁.q t.1 j₁ * σ₂.q t.2 j₂) •
      ∑ J, pJ q J • F (σ₁.o t.1 j₁) (σ₂.o t.2 j₂) J =
      L * ((1 / 2 : ℂ) • ((a₁ t.1)ᴴ * Y * a₂ t.2) + (1 / 2 : ℂ) • ((a₂ t.2)ᴴ * Y * a₁ t.1)) * Rt := by
    intro t
    simp only [hF]
    have e1 := bilin_expand (σ₁.w t.1) (σ₂.w t.2) (σ₁.q t.1) (σ₂.q t.2)
      (fun j => (U (σ₁.o t.1 j))ᴴ) (fun j => U (σ₂.o t.2 j)) Y
    have e2 := bilin_expand (σ₂.w t.2) (σ₁.w t.1) (σ₂.q t.2) (σ₁.q t.1)
      (fun j => (U (σ₂.o t.2 j))ᴴ) (fun j => U (σ₁.o t.1 j)) Y
    rw [← conj_real_sum] at e1 e2
    simp only [ha₁, ha₂]
    rw [← e1, ← e2]
    simp only [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul, Finset.mul_sum,
      Finset.sum_mul, smul_add, Finset.smul_sum, Finset.sum_add_distrib]
    congr 1
    · refine Finset.sum_congr rfl fun j₁ _ => Finset.sum_congr rfl fun j₂ _ => ?_
      rw [smul_comm (σ₁.q t.1 j₁ * σ₂.q t.2 j₂) (1 / 2 : ℂ), smul_comm (σ₁.w t.1 * σ₂.w t.2) (1 / 2 : ℂ)]
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j₂ _ => Finset.sum_congr rfl fun j₁ _ => ?_
      rw [smul_comm (σ₁.q t.1 j₁ * σ₂.q t.2 j₂) (1 / 2 : ℂ), smul_comm (σ₁.w t.1 * σ₂.w t.2) (1 / 2 : ℂ),
        mul_comm (σ₁.q t.1 j₁) (σ₂.q t.2 j₂), mul_comm (σ₁.w t.1) (σ₂.w t.2)]
  have hX₁ : HasSum (fun t : ℕ × ℕ => (a₁ t.1)ᴴ * Y * a₂ t.2) (Pᴴ * Y * P) := by
    have h := hasSum_mat_prod ((hasSum_conjTranspose h₁').mul_right Y) h₂'
    exact h
  have hX₂ : HasSum (fun t : ℕ × ℕ => (a₂ t.2)ᴴ * Y * a₁ t.1) (Pᴴ * Y * P) := by
    have h := hasSum_mat_prod ((hasSum_conjTranspose h₂').mul_right Y) h₁'
    exact (Equiv.prodComm ℕ ℕ).hasSum_iff.mpr h
  have hsum : HasSum (fun t : ℕ × ℕ =>
      L * ((1 / 2 : ℂ) • ((a₁ t.1)ᴴ * Y * a₂ t.2) + (1 / 2 : ℂ) • ((a₂ t.2)ᴴ * Y * a₁ t.1)) * Rt)
      (L * (Pᴴ * Y * P) * Rt) := by
    have h := (((hX₁.const_smul (1 / 2 : ℂ)).add (hX₂.const_smul (1 / 2 : ℂ))).mul_left L).mul_right Rt
    have hv : (1 / 2 : ℂ) • (Pᴴ * Y * P) + (1 / 2 : ℂ) • (Pᴴ * Y * P) = Pᴴ * Y * P := by
      rw [← add_smul]; norm_num
    rw [hv] at h
    exact h
  convert hsum using 1
  funext t
  exact key t

end Step

end L12

namespace L12

section Branch

variable {Q : Type} [Fintype Q] [DecidableEq Q]

lemma reset_eq (m : Monomial Q) :
    (1 : Op Q) + (((resetIfZero m).coeff : ℝ) : ℂ) • (resetIfZero m).op =
      1 + ((m.coeff : ℝ) : ℂ) • m.op := by
  unfold resetIfZero
  split_ifs with h
  · simp [h]
  · rfl

lemma p_smul (p n : ℝ) (hp : p ≠ 0) (Y : Op Q) :
    p • ((1 : Op Q) + (((n / p : ℝ)) : ℂ) • Y) = ((p : ℝ) : ℂ) • (1 : Op Q) + ((n : ℝ) : ℂ) • Y := by
  rw [smul_add, ← Complex.coe_smul, ← Complex.coe_smul, smul_smul]
  congr 2
  have hp' : (p : ℂ) ≠ 0 := by exact_mod_cast hp
  push_cast
  field_simp

lemma branch_sum (q : ℝ) (hq0 : 0 < q) (hq1 : q < 1) (o₁ o₂ : Outcome Q) (e : Monomial Q) :
    ∑ J : Fin 7, pJ q J • ((1 : Op Q) + (((resetIfZero (pinUpdate q J o₁ o₂ e)).coeff : ℝ) : ℂ) •
        (resetIfZero (pinUpdate q J o₁ o₂ e)).op) =
      (1 / 2 : ℂ) • ((1 + ((o₁.b : ℝ) : ℂ) • o₁.E)ᴴ * (1 + ((e.coeff : ℝ) : ℂ) • e.op) *
          (1 + ((o₂.b : ℝ) : ℂ) • o₂.E)) +
      (1 / 2 : ℂ) • ((1 + ((o₂.b : ℝ) : ℂ) • o₂.E)ᴴ * (1 + ((e.coeff : ℝ) : ℂ) • e.op) *
          (1 + ((o₁.b : ℝ) : ℂ) • o₁.E)) := by
  simp only [reset_eq]
  have hp0 : q ≠ 0 := hq0.ne'
  have hp1 : (1 - q) / 6 ≠ 0 := by
    have : 0 < (1 - q) / 6 := by linarith
    exact this.ne'
  have pj0 : pJ q 0 = q := by simp [pJ]
  have pjk : ∀ k : Fin 7, k ≠ 0 → pJ q k = (1 - q) / 6 := fun k hk => by simp [pJ, hk]
  set p := (1 - q) / 6 with hpdef
  have u0 : pinUpdate q 0 o₁ o₂ e = ⟨e.coeff / q, e.op, e.terms⟩ := by simp [pinUpdate, pj0]
  have u1 : pinUpdate q 1 o₁ o₂ e = ⟨o₁.b / p, (1 / 2 : ℂ) • (o₁.E + o₁.Eᴴ), o₁.C⟩ := by
    simp [pinUpdate, pjk 1 (by decide)]
  have u2 : pinUpdate q 2 o₁ o₂ e = ⟨o₂.b / p, (1 / 2 : ℂ) • (o₂.E + o₂.Eᴴ), o₂.C⟩ := by
    simp [pinUpdate, pjk 2 (by decide)]
  have u3 : pinUpdate q 3 o₁ o₂ e = ⟨o₁.b * e.coeff / p, (1 / 2 : ℂ) • (o₁.Eᴴ * e.op + e.op * o₁.E),
      e.terms ++ o₁.C⟩ := by simp [pinUpdate, pjk 3 (by decide)]
  have u4 : pinUpdate q 4 o₁ o₂ e = ⟨o₂.b * e.coeff / p, (1 / 2 : ℂ) • (o₂.Eᴴ * e.op + e.op * o₂.E),
      e.terms ++ o₂.C⟩ := by simp [pinUpdate, pjk 4 (by decide)]
  have u5 : pinUpdate q 5 o₁ o₂ e = ⟨o₁.b * o₂.b / p, (1 / 2 : ℂ) • (o₁.Eᴴ * o₂.E + o₂.Eᴴ * o₁.E),
      o₁.C ++ o₂.C⟩ := by simp [pinUpdate, pjk 5 (by decide)]
  have u6 : pinUpdate q 6 o₁ o₂ e = ⟨o₁.b * o₂.b * e.coeff / p,
      (1 / 2 : ℂ) • (o₂.Eᴴ * e.op * o₁.E + o₁.Eᴴ * e.op * o₂.E), e.terms ++ o₁.C ++ o₂.C⟩ := by
    simp [pinUpdate, pjk 6 (by decide)]
  rw [Fin.sum_univ_seven, u0, u1, u2, u3, u4, u5, u6, pj0, pjk 1 (by decide), pjk 2 (by decide),
    pjk 3 (by decide), pjk 4 (by decide), pjk 5 (by decide), pjk 6 (by decide)]
  simp only []
  rw [p_smul _ _ hp0, p_smul _ _ hp1, p_smul _ _ hp1, p_smul _ _ hp1, p_smul _ _ hp1, p_smul _ _ hp1,
    p_smul _ _ hp1]
  have hsum1 : ((q : ℝ) : ℂ) + 6 * ((p : ℝ) : ℂ) = 1 := by rw [hpdef]; push_cast; ring
  simp only [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul,
    Complex.star_def, Complex.conj_ofReal, Matrix.add_mul, Matrix.mul_add, Matrix.one_mul,
    Matrix.mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul, smul_add, Matrix.mul_assoc]
  push_cast
  linear_combination (norm := module) (hsum1) • (1 : Op Q)

end Branch

end L12

namespace L12

section Spec

variable {Q : Type} [Fintype Q] [DecidableEq Q]

open T35

lemma restrict_sub (c : PauliWord Q → ℝ) (S K : Finset Q) :
    ham (restrictIn c S) - ham (restrictTouching c S K) = ham (restrictIn c (S \ K)) := by
  unfold ham
  rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [← sub_smul]
  congr 1
  unfold restrictIn restrictTouching
  by_cases h1 : pauliSupport P ⊆ S
  · by_cases h2 : (pauliSupport P ∩ K).Nonempty
    · have h3 : ¬ pauliSupport P ⊆ S \ K := by
        intro h; obtain ⟨x, hx⟩ := h2
        rw [Finset.mem_inter] at hx
        exact (Finset.mem_sdiff.mp (h hx.1)).2 hx.2
      rw [if_pos h1, if_pos ⟨h1, h2⟩, if_neg h3]; simp
    · have h3 : pauliSupport P ⊆ S \ K := by
        intro x hx
        exact Finset.mem_sdiff.mpr ⟨h1 hx, fun hxK => h2 ⟨x, Finset.mem_inter.mpr ⟨hx, hxK⟩⟩⟩
      rw [if_pos h1, if_neg (fun h => h2 h.2), if_pos h3]; simp
  · have h3 : ¬ pauliSupport P ⊆ S \ K := fun h => h1 (h.trans Finset.sdiff_subset)
    rw [if_neg h1, if_neg (fun h => h1 h.1), if_neg h3]; simp

lemma ham_herm (c : PauliWord Q → ℝ) : (ham c)ᴴ = ham c := by
  unfold ham
  rw [Matrix.conjTranspose_sum]
  refine Finset.sum_congr rfl fun P _ => ?_
  rw [Matrix.conjTranspose_smul, pauliOp_herm]
  simp [Complex.star_def, Complex.conj_ofReal]

lemma exp_herm (c : PauliWord Q → ℝ) (r : ℝ) :
    (NormedSpace.exp (((r : ℝ) : ℂ) • ham c))ᴴ = NormedSpace.exp (((r : ℝ) : ℂ) • ham c) := by
  rw [← Matrix.exp_conjTranspose, Matrix.conjTranspose_smul, ham_herm]
  simp [Complex.star_def, Complex.conj_ofReal]

lemma boltz_split (c : PauliWord Q → ℝ) (S K : Finset Q) (η : ℝ) :
    boltz (ham (restrictIn c S)) η =
      propagator (ham (restrictIn c S)) (ham (restrictTouching c S K)) η *
        boltz (ham (restrictIn c (S \ K))) η := by
  unfold propagator boltz
  rw [restrict_sub, Matrix.mul_assoc]
  have h := exp_mul_exp_neg (((η : ℝ) : ℂ) • ham (restrictIn c (S \ K)))
  rw [← neg_smul, ← Complex.ofReal_neg] at h
  rw [h, Matrix.mul_one]

lemma pauliOp_comm_disj (P P' : PauliWord Q) (h : Disjoint (pauliSupport P) (pauliSupport P')) :
    Commute (pauliOp P) (pauliOp P') := by
  apply pauliOp_commute
  intro x
  by_cases hx : P x = 0
  · rw [hx]; exact sgn_zero_left _
  · have : P' x = 0 := by
      by_contra h'
      exact Finset.disjoint_left.mp h (show x ∈ pauliSupport P by simp [pauliSupport, hx])
        (show x ∈ pauliSupport P' by simp [pauliSupport, h'])
    rw [this]; exact sgn_zero_right _

lemma listProd_comm (L : List (PauliWord Q)) (P : PauliWord Q)
    (h : ∀ w ∈ L, Disjoint (pauliSupport w) (pauliSupport P)) :
    Commute (listProd L) (pauliOp P) := by
  induction L with
  | nil => simp [listProd]
  | cons w L ih =>
    simp only [listProd, List.map_cons, List.prod_cons]
    exact (pauliOp_comm_disj w P (h w List.mem_cons_self)).mul_left
      (ih fun w' hw' => h w' (List.mem_cons_of_mem _ hw'))

lemma pauliProd_comm {C : List (PauliWord Q)} {E : Op Q} (hE : IsPauliProd C E) (P : PauliWord Q)
    (h : ∀ w ∈ C, Disjoint (pauliSupport w) (pauliSupport P)) : Commute E (pauliOp P) := by
  obtain ⟨ω, L, _, hL, rfl⟩ := hE
  exact (listProd_comm L P (fun w hw => h w (hL.subset hw))).smul_left ω

lemma comm_conj {E X : Op Q} (h : Commute E X) (hX : Xᴴ = X) : Commute Eᴴ X := by
  have := congrArg Matrix.conjTranspose h.eq
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hX] at this
  exact this.symm

lemma hermMono_comm {X : Op Q} {C : List (PauliWord Q)} (hX : IsHermitianMonomial X C)
    (P : PauliWord Q) (h : ∀ w ∈ C, Disjoint (pauliSupport w) (pauliSupport P)) :
    Commute X (pauliOp P) := by
  induction hX with
  | base => exact Commute.one_left _
  | step hX' hE₁ hE₂ ih =>
    have h1 := pauliProd_comm hE₁ P (fun w hw => h w (by simp [hw]))
    have h2 := pauliProd_comm hE₂ P (fun w hw => h w (by simp [hw]))
    have ihX := ih (fun w hw => h w (by simp [hw]))
    have h1' := comm_conj h1 (pauliOp_herm P)
    have h2' := comm_conj h2 (pauliOp_herm P)
    exact (((h1.mul_left ihX).mul_left h2').add_left ((h2.mul_left ihX).mul_left h1')).smul_left _

lemma mono_comm_ham {X : Op Q} {C : List (PauliWord Q)} (hX : IsHermitianMonomial X C)
    (S : Finset Q) (hC : ∀ w ∈ C, Disjoint (pauliSupport w) S) (c : PauliWord Q → ℝ)
    (S' : Finset Q) (hS' : S' ⊆ S) : Commute X (ham (restrictIn c S')) := by
  unfold ham
  refine Commute.sum_right _ _ _ fun P _ => ?_
  unfold restrictIn
  split_ifs with hP
  · exact (hermMono_comm hX P fun w hw =>
      Finset.disjoint_of_subset_right (hP.trans hS') (hC w hw)).smul_right _
  · simp

lemma sigma_append (l : Config Q) (m : Monomial Q) :
    sigma (l ++ [m]) = sigma l * (1 + ((m.coeff : ℝ) : ℂ) • m.op) := by
  simp [sigma, List.map_append, List.prod_append]

lemma sigma_comm (l : Config Q) (Y : Op Q) (h : ∀ m ∈ l, Commute m.op Y) :
    Commute (sigma l) Y := by
  induction l with
  | nil => simp [sigma]
  | cons m l ih =>
    have ih' := ih (fun m' hm' => h m' (List.mem_cons_of_mem _ hm'))
    simp only [sigma, List.map_cons, List.prod_cons] at ih' ⊢
    exact ((Commute.one_left Y).add_left ((h m List.mem_cons_self).smul_left _)).mul_left ih'

lemma disj_of_uSet {S : Finset Q} {C : List (PauliWord Q)} (h : uSet S C = ∅) :
    ∀ w ∈ C, Disjoint (pauliSupport w) S := by
  intro w hw
  rw [Finset.disjoint_iff_inter_eq_empty]
  by_contra hne
  have : w ∈ uSet S C := by
    simp only [uSet, Finset.mem_filter, List.mem_toFinset]
    exact ⟨hw, Finset.nonempty_iff_ne_empty.mpr hne⟩
  rw [h] at this
  exact absurd this (Finset.notMem_empty w)

end Spec

end L12

open QThermalClassical L12 T35 in
theorem solution {Q : Type} [Fintype Q] [DecidableEq Q] (c : PauliWord Q → ℝ)
    (hc0 : c (fun _ => 0) = 0) (β q : ℝ) (hq0 : 0 < q) (hq1 : q < 1)
    (S : Finset Q) (χ : Config Q) (hχ : IsValidConfig χ) (hinv : PinInvariant S χ)
    (a : PauliWord Q) (ha : IsAdmissible c S χ a) (σ₁ σ₂ : Sampler Q)
    (h₁ : σ₁.HasExpect (fun o => 1 + ((o.b : ℝ) : ℂ) • o.E)
      (propagator (ham (restrictIn c S)) (ham (restrictTouching c S (pauliSupport a))) (β / 2)))
    (h₂ : σ₂.HasExpect (fun o => 1 + ((o.b : ℝ) : ℂ) • o.E)
      (propagator (ham (restrictIn c S)) (ham (restrictTouching c S (pauliSupport a))) (β / 2))) :
    HasStepExpect q σ₁ σ₂
      (fun o₁ o₂ J =>
        boltz (ham (restrictIn c (pinStep q S χ a o₁ o₂ J).1)) (β / 2) *
          sigma (pinStep q S χ a o₁ o₂ J).2 *
          boltz (ham (restrictIn c (pinStep q S χ a o₁ o₂ J).1)) (β / 2))
      (boltz (ham (restrictIn c S)) (β / 2) * sigma χ * boltz (ham (restrictIn c S)) (β / 2)) := by
  obtain ⟨χ', hχ'⟩ : ∃ χ' : Config Q, χ' = (match χ.getLast? with
      | some e => if (uSet S e.terms).Nonempty then χ else χ ++ [⟨0, 1, []⟩]
      | none => χ ++ [⟨0, 1, []⟩]) := ⟨_, rfl⟩
  obtain ⟨e, he⟩ : ∃ e : Monomial Q, e = χ'.getLast?.getD ⟨0, 1, []⟩ := ⟨_, rfl⟩
  have hstep : ∀ o₁ o₂ J, pinStep q S χ a o₁ o₂ J =
      (S \ pauliSupport a, χ'.dropLast ++ [resetIfZero (pinUpdate q J o₁ o₂ e)]) := by
    intro o₁ o₂ J; rw [he, hχ']; rfl
  -- structural facts about `χ'`
  have hfacts : sigma χ = sigma χ' ∧ χ' ≠ [] ∧
      ∀ m ∈ χ'.dropLast, IsHermitianMonomial m.op m.terms ∧ uSet S m.terms = ∅ := by
    have hmemχ : ∀ m ∈ χ.dropLast, IsHermitianMonomial m.op m.terms ∧ uSet S m.terms = ∅ :=
      fun m hm => ⟨hχ.1 m ((List.dropLast_sublist χ).subset hm), hinv m hm⟩
    rcases hl : χ.getLast? with _ | e₀
    · rw [hl] at hχ'
      simp only at hχ'
      have h0 : χ = [] := List.getLast?_eq_none_iff.mp hl
      subst h0
      refine ⟨?_, ?_, ?_⟩
      · rw [hχ', sigma_append]; simp
      · rw [hχ']; simp
      · rw [hχ']; simp
    · rw [hl] at hχ'
      simp only at hχ'
      by_cases hu : (uSet S e₀.terms).Nonempty
      · rw [if_pos hu] at hχ'
        subst hχ'
        refine ⟨rfl, ?_, hmemχ⟩
        intro h0; rw [h0] at hl; simp at hl
      · rw [if_neg hu] at hχ'
        subst hχ'
        refine ⟨?_, by simp, ?_⟩
        · rw [sigma_append]; simp
        · rw [List.dropLast_concat]
          intro m hm
          have hne : χ ≠ [] := by intro h0; rw [h0] at hl; simp at hl
          have hdl := List.dropLast_append_getLast hne
          rw [← hdl, List.mem_append, List.mem_singleton] at hm
          rcases hm with hm | hm
          · exact hmemχ m hm
          · refine ⟨hχ.1 m (by rw [hm]; exact List.getLast_mem hne), ?_⟩
            have : χ.getLast hne = e₀ := by
              rw [List.getLast?_eq_getLast hne] at hl; exact Option.some_injective _ hl
            rw [hm, this]
            exact Finset.not_nonempty_iff_eq_empty.mp hu
  obtain ⟨hσ, hne, hC⟩ := hfacts
  have hσ' : sigma χ' = sigma χ'.dropLast * (1 + ((e.coeff : ℝ) : ℂ) • e.op) := by
    have he' : e = χ'.getLast hne := by rw [he, List.getLast?_eq_getLast hne]; rfl
    conv_lhs => rw [← List.dropLast_append_getLast hne]
    rw [sigma_append, he']
  -- names
  set η : ℝ := β / 2 with hη
  set HS := ham (restrictIn c S) with hHS
  set HSh := ham (restrictIn c (S \ pauliSupport a)) with hHSh
  set P := propagator HS (ham (restrictTouching c S (pauliSupport a))) η with hP
  set B := boltz HSh η with hB
  set R := sigma χ'.dropLast with hR
  set Y : Op Q := 1 + ((e.coeff : ℝ) : ℂ) • e.op with hY
  have hRS : Commute R HS := sigma_comm _ _ fun m hm =>
    mono_comm_ham (hC m hm).1 S (disj_of_uSet (hC m hm).2) c S subset_rfl
  have hRSh : Commute R HSh := sigma_comm _ _ fun m hm =>
    mono_comm_ham (hC m hm).1 S (disj_of_uSet (hC m hm).2) c _ Finset.sdiff_subset
  have hPe : P = NormedSpace.exp (((-η : ℝ) : ℂ) • HS) * NormedSpace.exp (((η : ℝ) : ℂ) • HSh) := by
    rw [hP]; unfold propagator; rw [restrict_sub]
  have hRPh : Commute R Pᴴ := by
    rw [hPe, Matrix.conjTranspose_mul, exp_herm, exp_herm]
    exact (commute_exp (hRSh.smul_right _)).mul_right (commute_exp (hRS.smul_right _))
  have hBh : Bᴴ = B := exp_herm _ _
  have hsplit : boltz HS η = P * B := boltz_split c S (pauliSupport a) η
  have hsplit' : boltz HS η = B * Pᴴ := by
    have h := congrArg Matrix.conjTranspose hsplit
    rw [show (boltz HS η)ᴴ = boltz HS η from exp_herm _ _, Matrix.conjTranspose_mul, hBh] at h
    exact h
  have hval : boltz HS η * sigma χ * boltz HS η = (B * R) * (Pᴴ * Y * P) * B := by
    rw [hσ, hσ']
    nth_rewrite 1 [hsplit']
    rw [hsplit]
    have e1 : Pᴴ * R = R * Pᴴ := hRPh.eq.symm
    calc B * Pᴴ * (R * Y) * (P * B) = B * (Pᴴ * R) * Y * P * B := by
          simp only [Matrix.mul_assoc]
      _ = B * (R * Pᴴ) * Y * P * B := by rw [e1]
      _ = (B * R) * (Pᴴ * Y * P) * B := by simp only [Matrix.mul_assoc]
  rw [hval]
  refine stepExpect q σ₁ σ₂ (fun o => 1 + ((o.b : ℝ) : ℂ) • o.E) P Y (B * R) B h₁ h₂ _ ?_
  intro o₁ o₂
  simp only [hstep, sigma_append]
  have hJ : ∀ J : Fin 7, pJ q J • (B * (R * ((1 : Op Q) +
      (((resetIfZero (pinUpdate q J o₁ o₂ e)).coeff : ℝ) : ℂ) • (resetIfZero (pinUpdate q J o₁ o₂ e)).op)) * B) =
      (B * R) * (pJ q J • ((1 : Op Q) + (((resetIfZero (pinUpdate q J o₁ o₂ e)).coeff : ℝ) : ℂ) •
        (resetIfZero (pinUpdate q J o₁ o₂ e)).op)) * B := by
    intro J
    rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc B R]
  rw [Finset.sum_congr rfl fun J _ => hJ J, ← Finset.sum_mul, ← Finset.mul_sum,
    branch_sum q hq0 hq1 o₁ o₂ e]

