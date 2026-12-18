-- Prove2me | solution 1 for QuantumCycleColoring.FourColor.Supplement.lemma_B_2
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T01:48:38.972907+00:00
-- url     : https://prove2.me/submissions/01b74a58-f9b4-48ea-bea7-36159bbd2542

import Mathlib
import Definitions.hex_21.hex_b2.Def_QuantumCycleColoring_FourColor_MatrixAnalysis
import Theorems.hex_87.hex_72.Thm_QuantumCycleColoring_FourColor_lemma_4_7

open scoped Kronecker ComplexOrder

open QuantumCycleColoring.FourColor Matrix

namespace LB2

variable {d : Type} [Fintype d] [DecidableEq d]
set_option linter.unusedSectionVars false

abbrev Cfg (d : Type) := (d × d) × ((d × d) × (d × d))

/-- The triangle state `Ψ(α₀,β₁) Ψ(α₁,β₂) Ψ(α₂,β₀)`. -/
def Phi (Ψ : d × d → ℂ) (x : Cfg d) : ℂ :=
  Ψ (x.1.2, x.2.1.1) * Ψ (x.2.1.2, x.2.2.1) * Ψ (x.2.2.2, x.1.1)

/-- Expectation of `Q₀ ⊗ Q₁ ⊗ Q₂` in the triangle state. -/
noncomputable def ev (Ψ : d × d → ℂ) (Q₀ Q₁ Q₂ : Matrix (d × d) (d × d) ℂ) : ℂ :=
  star (Phi Ψ) ⬝ᵥ ((Q₀ ⊗ₖ (Q₁ ⊗ₖ Q₂)) *ᵥ Phi Ψ)

lemma ev_sub0 (Ψ : d × d → ℂ) (Q Q' Q₁ Q₂ : Matrix (d × d) (d × d) ℂ) :
    ev Ψ (Q - Q') Q₁ Q₂ = ev Ψ Q Q₁ Q₂ - ev Ψ Q' Q₁ Q₂ := by
  unfold ev
  simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

lemma ev_sub1 (Ψ : d × d → ℂ) (Q₀ Q Q' Q₂ : Matrix (d × d) (d × d) ℂ) :
    ev Ψ Q₀ (Q - Q') Q₂ = ev Ψ Q₀ Q Q₂ - ev Ψ Q₀ Q' Q₂ := by
  unfold ev
  simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

lemma ev_sub2 (Ψ : d × d → ℂ) (Q₀ Q₁ Q Q' : Matrix (d × d) (d × d) ℂ) :
    ev Ψ Q₀ Q₁ (Q - Q') = ev Ψ Q₀ Q₁ Q - ev Ψ Q₀ Q₁ Q' := by
  unfold ev
  simp only [dotProduct, mulVec, kroneckerMap_apply, Matrix.sub_apply, sub_mul, mul_sub,
    Finset.sum_sub_distrib]

lemma ev_nonneg (Ψ : d × d → ℂ) (Q₀ Q₁ Q₂ : Matrix (d × d) (d × d) ℂ) (h₀ : Q₀.PosSemidef)
    (h₁ : Q₁.PosSemidef) (h₂ : Q₂.PosSemidef) : 0 ≤ (ev Ψ Q₀ Q₁ Q₂).re :=
  (h₀.kronecker (h₁.kronecker h₂)).re_dotProduct_nonneg (Phi Ψ)

/-- Cyclic rotation of the three vertices. -/
def rotE : Cfg d ≃ Cfg d where
  toFun x := (x.2.1, (x.2.2, x.1))
  invFun x := (x.2.2, (x.1, x.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

lemma Phi_rot (Ψ : d × d → ℂ) (x : Cfg d) : Phi Ψ (rotE x) = Phi Ψ x := by
  simp only [Phi, rotE, Equiv.coe_fn_mk]; ring

lemma ev_rot (Ψ : d × d → ℂ) (Q₀ Q₁ Q₂ : Matrix (d × d) (d × d) ℂ) :
    ev Ψ Q₁ Q₂ Q₀ = ev Ψ Q₀ Q₁ Q₂ := by
  unfold ev
  simp only [dotProduct, mulVec, Pi.star_apply]
  rw [← Equiv.sum_comp rotE]
  apply Finset.sum_congr rfl
  intro x _
  rw [← Equiv.sum_comp rotE, Phi_rot]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  rw [Phi_rot]
  simp only [kroneckerMap_apply, rotE, Equiv.coe_fn_mk]
  ring

lemma mulVec_k11 (Q₀ : Matrix (d × d) (d × d) ℂ) (v : Cfg d → ℂ) (x : Cfg d) :
    ((Q₀ ⊗ₖ ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ (1 : Matrix (d × d) (d × d) ℂ))) *ᵥ v) x =
      ∑ y₀, Q₀ x.1 y₀ * v (y₀, x.2) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y₀ _
  rw [Fintype.sum_prod_type]
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single x.2.1]
  · rw [Finset.sum_eq_single x.2.2]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp
  · intro b _ hb
    apply Finset.sum_eq_zero; intro c _
    simp [Ne.symm hb]
  · simp

lemma mulVec_kk1 (Q₀ Q₁ : Matrix (d × d) (d × d) ℂ) (v : Cfg d → ℂ) (x : Cfg d) :
    ((Q₀ ⊗ₖ (Q₁ ⊗ₖ (1 : Matrix (d × d) (d × d) ℂ))) *ᵥ v) x =
      ∑ y₀, ∑ y₁, Q₀ x.1 y₀ * Q₁ x.2.1 y₁ * v (y₀, (y₁, x.2.2)) := by
  simp only [mulVec, dotProduct, kroneckerMap_apply, Matrix.one_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y₀ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y₁ _
  simp only [mul_ite, mul_one, mul_zero, ite_mul, zero_mul]
  rw [Finset.sum_eq_single x.2.2]
  · simp
  · intro b _ hb; simp [Ne.symm hb]
  · simp

/-- Relabelling a configuration by its three edges. -/
def edgeE : Cfg d ≃ Cfg d where
  toFun x := ((x.1.2, x.2.1.1), ((x.2.1.2, x.2.2.1), (x.2.2.2, x.1.1)))
  invFun e := ((e.2.2.2, e.1.1), ((e.1.2, e.2.1.1), (e.2.1.2, e.2.2.1)))
  left_inv _ := rfl
  right_inv _ := rfl

lemma ev_one (Ψ : d × d → ℂ) :
    ev Ψ 1 1 1 = (∑ p, star (Ψ p) * Ψ p) ^ 3 := by
  have h1 : ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ ((1 : Matrix (d × d) (d × d) ℂ) ⊗ₖ
      (1 : Matrix (d × d) (d × d) ℂ))) *ᵥ Phi Ψ = Phi Ψ := by
    funext x
    rw [mulVec_k11]
    simp [Matrix.one_apply]
  unfold ev
  rw [h1]
  simp only [dotProduct, Pi.star_apply]
  have h2 : ∀ x : Cfg d, star (Phi Ψ x) * Phi Ψ x =
      (fun e : Cfg d => star (Ψ e.1 * Ψ e.2.1 * Ψ e.2.2) * (Ψ e.1 * Ψ e.2.1 * Ψ e.2.2)) (edgeE x) := by
    intro x; rfl
  simp only [h2]
  rw [Equiv.sum_comp edgeE (fun e : Cfg d => star (Ψ e.1 * Ψ e.2.1 * Ψ e.2.2) *
    (Ψ e.1 * Ψ e.2.1 * Ψ e.2.2))]
  rw [show (∑ p, star (Ψ p) * Ψ p) ^ 3 = ∑ e₁, ∑ e₂, ∑ e₃,
      (star (Ψ e₁) * Ψ e₁) * (star (Ψ e₂) * Ψ e₂) * (star (Ψ e₃) * Ψ e₃) by
    rw [pow_succ, pow_two, Finset.sum_mul_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro e₁ _
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl; intro e₂ _
    rw [Finset.mul_sum]]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e₁ _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro e₂ _
  apply Finset.sum_congr rfl; intro e₃ _
  simp only [star_mul']
  ring

lemma rho_apply (Ψ : d × d → ℂ) (j j' : d) :
    ptraceA (ketBra Ψ) j j' = ∑ i, Ψ (i, j) * star (Ψ (i, j')) := by
  simp [ptraceA, ketBra, vecMulVec_apply]

lemma rhobar_apply (Ψ : d × d → ℂ) (i i' : d) :
    ptraceB (ketBra Ψ) i i' = ∑ j, Ψ (i, j) * star (Ψ (i', j)) := by
  simp [ptraceB, ketBra, vecMulVec_apply]

lemma inner_mass (Ψ : d × d → ℂ) (hΨ : ∑ p, star (Ψ p) * Ψ p = 1) (x₀ y₀ : d × d) :
    ∑ x' : (d × d) × (d × d), star (Phi Ψ (x₀, x')) * Phi Ψ (y₀, x') =
      (∑ i, Ψ (i, y₀.1) * star (Ψ (i, x₀.1))) * (∑ j, Ψ (y₀.2, j) * star (Ψ (x₀.2, j))) := by
  have hΨ' : ∑ a, ∑ b, star (Ψ (a, b)) * Ψ (a, b) = 1 := by rw [← hΨ, Fintype.sum_prod_type]
  have e : ∑ x' : (d × d) × (d × d), star (Phi Ψ (x₀, x')) * Phi Ψ (y₀, x') =
      ∑ b₁, ∑ a₁, ∑ b₂, ∑ a₂, (Ψ (y₀.2, b₁) * star (Ψ (x₀.2, b₁))) *
        ((star (Ψ (a₁, b₂)) * Ψ (a₁, b₂)) * (Ψ (a₂, y₀.1) * star (Ψ (a₂, x₀.1)))) := by
    rw [Fintype.sum_prod_type, Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₁ _
    apply Finset.sum_congr rfl; intro a₁ _
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₂ _
    apply Finset.sum_congr rfl; intro a₂ _
    simp only [Phi, star_mul']
    ring
  rw [e]
  have e2 : (∑ i, Ψ (i, y₀.1) * star (Ψ (i, x₀.1))) * (∑ j, Ψ (y₀.2, j) * star (Ψ (x₀.2, j))) =
      (∑ b₁, Ψ (y₀.2, b₁) * star (Ψ (x₀.2, b₁))) *
        ((∑ a₁, ∑ b₂, star (Ψ (a₁, b₂)) * Ψ (a₁, b₂)) * (∑ a₂, Ψ (a₂, y₀.1) * star (Ψ (a₂, x₀.1)))) := by
    rw [hΨ', one_mul, mul_comm]
  rw [e2, Finset.sum_mul]
  apply Finset.sum_congr rfl; intro b₁ _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro a₁ _
  rw [Finset.sum_mul, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b₂ _
  rw [Finset.mul_sum, Finset.mul_sum]

lemma ev_mass (Ψ : d × d → ℂ) (hΨ : ∑ p, star (Ψ p) * Ψ p = 1) (P : Matrix (d × d) (d × d) ℂ) :
    ev Ψ P 1 1 = Matrix.trace (P * (ptraceA (ketBra Ψ) ⊗ₖ ptraceB (ketBra Ψ))) := by
  unfold ev
  simp only [dotProduct, Pi.star_apply, mulVec_k11]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, rho_apply, rhobar_apply]
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x₀ _
  have : ∑ x' : (d × d) × (d × d), star (Phi Ψ (x₀, x')) * ∑ y₀, P (x₀, x').1 y₀ * Phi Ψ (y₀, (x₀, x').2) =
      ∑ y₀, P x₀ y₀ * ∑ x' : (d × d) × (d × d), star (Phi Ψ (x₀, x')) * Phi Ψ (y₀, x') := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y₀ _
    apply Finset.sum_congr rfl; intro x' _
    ring
  rw [this]
  apply Finset.sum_congr rfl; intro y₀ _
  rw [inner_mass Ψ hΨ]

lemma inner_energy (Ψ : d × d → ℂ) (x₀ x₁ y₀ y₁ : d × d) :
    ∑ x₂ : d × d, star (Phi Ψ (x₀, (x₁, x₂))) * Phi Ψ (y₀, (y₁, x₂)) =
      (∑ i, Ψ (i, y₀.1) * star (Ψ (i, x₀.1))) * (Ψ (y₀.2, y₁.1) * star (Ψ (x₀.2, x₁.1))) *
        (∑ j, Ψ (y₁.2, j) * star (Ψ (x₁.2, j))) := by
  have e : ∑ x₂ : d × d, star (Phi Ψ (x₀, (x₁, x₂))) * Phi Ψ (y₀, (y₁, x₂)) =
      ∑ b₂, ∑ a₂, (Ψ (y₀.2, y₁.1) * star (Ψ (x₀.2, x₁.1))) *
        ((Ψ (y₁.2, b₂) * star (Ψ (x₁.2, b₂))) * (Ψ (a₂, y₀.1) * star (Ψ (a₂, x₀.1)))) := by
    rw [Fintype.sum_prod_type]
    apply Finset.sum_congr rfl; intro b₂ _
    apply Finset.sum_congr rfl; intro a₂ _
    simp only [Phi, star_mul']
    ring
  rw [e]
  rw [show (∑ i, Ψ (i, y₀.1) * star (Ψ (i, x₀.1))) * (Ψ (y₀.2, y₁.1) * star (Ψ (x₀.2, x₁.1))) *
        (∑ j, Ψ (y₁.2, j) * star (Ψ (x₁.2, j))) =
      (Ψ (y₀.2, y₁.1) * star (Ψ (x₀.2, x₁.1))) *
        ((∑ b₂, Ψ (y₁.2, b₂) * star (Ψ (x₁.2, b₂))) * (∑ a₂, Ψ (a₂, y₀.1) * star (Ψ (a₂, x₀.1)))) by
      ring]
  rw [Finset.sum_mul_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro b₂ _
  rw [Finset.mul_sum]

lemma ev_energy (Ψ : d × d → ℂ) (P : Matrix (d × d) (d × d) ℂ) :
    ev Ψ P P 1 = Matrix.trace ((P ⊗ₖ P) * Matrix.reindex (regAssoc d) (regAssoc d)
      ((ptraceA (ketBra Ψ) ⊗ₖ ketBra Ψ) ⊗ₖ ptraceB (ketBra Ψ))) := by
  unfold ev
  simp only [dotProduct, Pi.star_apply, mulVec_kk1]
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, kroneckerMap_apply, Matrix.reindex_apply,
    Matrix.submatrix_apply, rho_apply, rhobar_apply]
  conv_lhs => rw [Fintype.sum_prod_type]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x₀ _
  conv_lhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro x₁ _
  have : ∑ x₂ : d × d, star (Phi Ψ (x₀, (x₁, x₂))) *
      ∑ y₀, ∑ y₁, P (x₀, (x₁, x₂)).1 y₀ * P (x₀, (x₁, x₂)).2.1 y₁ * Phi Ψ (y₀, (y₁, (x₀, (x₁, x₂)).2.2)) =
      ∑ y₀, ∑ y₁, P x₀ y₀ * P x₁ y₁ *
        ∑ x₂ : d × d, star (Phi Ψ (x₀, (x₁, x₂))) * Phi Ψ (y₀, (y₁, x₂)) := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y₀ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro y₁ _
    apply Finset.sum_congr rfl; intro x₂ _
    ring
  rw [this]
  conv_rhs => rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl; intro y₀ _
  apply Finset.sum_congr rfl; intro y₁ _
  rw [inner_energy]
  simp only [regAssoc, Equiv.coe_fn_symm_mk, ketBra, vecMulVec_apply, Pi.star_apply]

end LB2

open LB2

theorem solution {d : Type} [Fintype d] [DecidableEq d]
    (P : Matrix (d × d) (d × d) ℂ) (hP : P.PosSemidef) (hPI : (1 - P).PosSemidef)
    (Λ : Matrix d d ℂ) (hΛ : Λ.PosSemidef) (hΛF : frobNorm Λ = 1)
    (hm : 1 / 3 ≤ mass Λ P) :
    mass Λ P * (3 * mass Λ P - 1) / 2 ≤ energy Λ P := by
  have h47 := QuantumCycleColoring.FourColor.lemma_4_7 P hP hPI Λ hΛ hΛF
  simp only at h47
  obtain ⟨hM, hE⟩ := h47
  set Ψ : d × d → ℂ := vecM (conjM Λ) with hΨdef
  have hΨ : ∑ p, star (Ψ p) * Ψ p = 1 := by
    have hF : ∑ i, ∑ j, ‖Λ i j‖ ^ 2 = 1 := by
      have h0 : 0 ≤ ∑ i, ∑ j, ‖Λ i j‖ ^ 2 := by positivity
      have := hΛF
      unfold frobNorm at this
      rw [Real.sqrt_eq_one] at this
      exact this
    rw [Fintype.sum_prod_type]
    have : ∀ i j, star (Ψ (i, j)) * Ψ (i, j) = ((‖Λ i j‖ ^ 2 : ℝ) : ℂ) := by
      intro i j
      simp only [hΨdef, vecM, conjM, Matrix.map_apply, star_star]
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp only [this]
    rw [← Complex.ofReal_one, ← hF]
    push_cast
    rfl
  set m := mass Λ P with hmdef
  set E := energy Λ P with hEdef
  have hm' : ev Ψ P 1 1 = (m : ℂ) := by rw [ev_mass Ψ hΨ, hM]
  have hE' : ev Ψ P P 1 = (E : ℂ) := by rw [ev_energy, hE]
  have r1 : ev Ψ 1 P 1 = (m : ℂ) := by rw [← ev_rot Ψ 1 P 1, hm']
  have r2 : ev Ψ 1 1 P = (m : ℂ) := by rw [ev_rot Ψ P 1 1, hm']
  have r3 : ev Ψ 1 P P = (E : ℂ) := by rw [← ev_rot Ψ 1 P P, hE']
  have r4 : ev Ψ P 1 P = (E : ℂ) := by rw [ev_rot Ψ P P 1, hE']
  have h111 : ev Ψ 1 1 1 = 1 := by rw [ev_one, hΨ, one_pow]
  have h1 := ev_nonneg Ψ (1 - P) 1 1 hPI Matrix.PosSemidef.one Matrix.PosSemidef.one
  have h2 := ev_nonneg Ψ (1 - P) (1 - P) 1 hPI hPI Matrix.PosSemidef.one
  have h3 := ev_nonneg Ψ (1 - P) (1 - P) (1 - P) hPI hPI hPI
  have hT := ev_nonneg Ψ P P P hP hP hP
  simp only [ev_sub0, ev_sub1, ev_sub2, h111, hm', hE', r1, r2, r3, r4] at h1 h2 h3
  simp only [Complex.sub_re, Complex.add_re, Complex.one_re, Complex.ofReal_re] at h1 h2 h3
  by_cases hc : m ≤ 2 / 3
  · nlinarith
  · nlinarith
