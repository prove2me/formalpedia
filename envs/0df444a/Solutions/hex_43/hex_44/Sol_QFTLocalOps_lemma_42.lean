-- Prove2me | solution 1 for QFTLocalOps.lemma_42
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:34:17.157708+00:00
-- url     : https://prove2.me/submissions/29be073d-ce16-4b24-a34e-2f0350d14e37

import Mathlib
import Definitions.hex_c8.hex_8f.Def_QFTLocalOps_Bell
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic

open QFTLocalOps
open scoped Matrix Kronecker ComplexOrder

namespace L42Aux

theorem quad_expand {ιA ιB : Type} [Fintype ιA] [Fintype ιB] (ψ : ιA × ιB → ℂ)
    (A : Matrix ιA ιA ℂ) (B : Matrix ιB ιB ℂ) :
    star ψ ⬝ᵥ ((A ⊗ₖ B) *ᵥ ψ) =
      ∑ i, ∑ j, ∑ i', ∑ j', star (ψ (i, j)) * (A i i' * B j j' * ψ (i', j')) := by
  simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Matrix.kroneckerMap_apply,
    Pi.star_apply, Finset.mul_sum]

theorem norm_expand {ιA ιB : Type} [Fintype ιA] [Fintype ιB] (ψ : ιA × ιB → ℂ) :
    star ψ ⬝ᵥ ψ = ∑ i, ∑ j, star (ψ (i, j)) * ψ (i, j) := by
  simp only [dotProduct, Fintype.sum_prod_type, Pi.star_apply]

theorem mem_Cq_of_gen {M N : ℕ} (P : Behavior M N) {ιA ιB : Type} [Fintype ιA] [Fintype ιB]
    [DecidableEq ιA] [DecidableEq ιB] (ψ : ιA × ιB → ℂ)
    (MA : Fin N → Fin M → Matrix ιA ιA ℂ) (MB : Fin N → Fin M → Matrix ιB ιB ℂ)
    (hψ : star ψ ⬝ᵥ ψ = 1) (hA : ∀ α a, (MA α a).PosSemidef) (hB : ∀ β b, (MB β b).PosSemidef)
    (hAs : ∀ α, ∑ a, MA α a = 1) (hBs : ∀ β, ∑ b, MB β b = 1)
    (hP : ∀ a b α β, ((P a b α β : ℝ) : ℂ) = star ψ ⬝ᵥ ((MA α a ⊗ₖ MB β b) *ᵥ ψ)) :
    P ∈ Cq M N := by
  classical
  let eA := Fintype.equivFin ιA
  let eB := Fintype.equivFin ιB
  refine ⟨Fintype.card ιA, Fintype.card ιB, fun x => ψ (eA.symm x.1, eB.symm x.2),
    fun α a => (MA α a).submatrix eA.symm eA.symm, fun β b => (MB β b).submatrix eB.symm eB.symm,
    ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [← hψ, norm_expand, norm_expand]
    refine Fintype.sum_equiv eA.symm _ _ (fun x => ?_)
    refine Fintype.sum_equiv eB.symm _ _ (fun y => ?_)
    rfl
  · intro α a
    exact (hA α a).submatrix eA.symm
  · intro β b
    exact (hB β b).submatrix eB.symm
  · intro α
    ext i j
    have h := congrFun (congrFun (hAs α) (eA.symm i)) (eA.symm j)
    simp only [Matrix.sum_apply] at h
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, h, Matrix.one_apply,
      eA.symm.injective.eq_iff]
  · intro β
    ext i j
    have h := congrFun (congrFun (hBs β) (eB.symm i)) (eB.symm j)
    simp only [Matrix.sum_apply] at h
    simp only [Matrix.sum_apply, Matrix.submatrix_apply, h, Matrix.one_apply,
      eB.symm.injective.eq_iff]
  · intro a b α β
    rw [hP, quad_expand, quad_expand]
    symm
    refine Fintype.sum_equiv eA.symm _ _ (fun x => ?_)
    refine Fintype.sum_equiv eB.symm _ _ (fun y => ?_)
    refine Fintype.sum_equiv eA.symm _ _ (fun x' => ?_)
    refine Fintype.sum_equiv eB.symm _ _ (fun y' => ?_)
    rfl

theorem psd_fromBlocks {m n : Type} [Fintype m] [Fintype n] {A : Matrix m m ℂ} {B : Matrix n n ℂ}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    (Matrix.fromBlocks A 0 0 B).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg ?_ ?_
  · exact Matrix.IsHermitian.fromBlocks hA.1 (by simp) hB.1
  · intro x
    have h1 := hA.dotProduct_mulVec_nonneg (fun i => x (Sum.inl i))
    have h2 := hB.dotProduct_mulVec_nonneg (fun i => x (Sum.inr i))
    have : star x ⬝ᵥ (Matrix.fromBlocks A 0 0 B *ᵥ x) =
        star (fun i => x (Sum.inl i)) ⬝ᵥ (A *ᵥ (fun i => x (Sum.inl i))) +
          star (fun i => x (Sum.inr i)) ⬝ᵥ (B *ᵥ (fun i => x (Sum.inr i))) := by
      simp only [dotProduct, Matrix.mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
        Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
        Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add, Pi.star_apply]
    rw [this]
    exact add_nonneg h1 h2

theorem sum_fromBlocks {m n : Type} {β : Type} (s : Finset β) (f : β → Matrix m m ℂ)
    (g : β → Matrix n n ℂ) :
    ∑ a ∈ s, Matrix.fromBlocks (f a) 0 0 (g a) = Matrix.fromBlocks (∑ a ∈ s, f a) 0 0 (∑ a ∈ s, g a) := by
  ext (i | i) (j | j) <;> simp [Matrix.sum_apply]

theorem star_sqrt_mul (t : ℝ) (ht : 0 ≤ t) :
    star ((Real.sqrt t : ℝ) : ℂ) * ((Real.sqrt t : ℝ) : ℂ) = (t : ℂ) := by
  rw [Complex.star_def, Complex.conj_ofReal, ← Complex.ofReal_mul, Real.mul_self_sqrt ht]

theorem Cq_convex (M N : ℕ) : Convex ℝ (Cq M N) := by
  intro P1 hP1 P2 hP2 t1 t2 ht1 ht2 hsum
  obtain ⟨d1, e1, ψ1, A1, B1, hψ1, hA1, hB1, hAs1, hBs1, hP1⟩ := hP1
  obtain ⟨d2, e2, ψ2, A2, B2, hψ2, hA2, hB2, hAs2, hBs2, hP2⟩ := hP2
  set s1 : ℂ := ((Real.sqrt t1 : ℝ) : ℂ) with hs1def
  set s2 : ℂ := ((Real.sqrt t2 : ℝ) : ℂ) with hs2def
  have hs1 : star s1 * s1 = (t1 : ℂ) := star_sqrt_mul t1 ht1
  have hs2 : star s2 * s2 = (t2 : ℂ) := star_sqrt_mul t2 ht2
  let ψ : (Fin d1 ⊕ Fin d2) × (Fin e1 ⊕ Fin e2) → ℂ := fun x =>
    Sum.elim (fun i => Sum.elim (fun j => s1 * ψ1 (i, j)) (fun _ => 0) x.2)
      (fun i => Sum.elim (fun _ => 0) (fun j => s2 * ψ2 (i, j)) x.2) x.1
  refine mem_Cq_of_gen _ ψ (fun α a => Matrix.fromBlocks (A1 α a) 0 0 (A2 α a))
    (fun β b => Matrix.fromBlocks (B1 β b) 0 0 (B2 β b)) ?_ ?_ ?_ ?_ ?_ ?_
  · rw [norm_expand] at hψ1 hψ2 ⊢
    simp only [Fintype.sum_sum_type, ψ, Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul,
      Finset.sum_const_zero, add_zero, zero_add]
    have e1' : ∑ i, ∑ j, star (s1 * ψ1 (i, j)) * (s1 * ψ1 (i, j)) =
        (t1 : ℂ) * ∑ i, ∑ j, star (ψ1 (i, j)) * ψ1 (i, j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul']
      linear_combination (star (ψ1 (i, j)) * ψ1 (i, j)) * hs1
    have e2' : ∑ i, ∑ j, star (s2 * ψ2 (i, j)) * (s2 * ψ2 (i, j)) =
        (t2 : ℂ) * ∑ i, ∑ j, star (ψ2 (i, j)) * ψ2 (i, j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [star_mul']
      linear_combination (star (ψ2 (i, j)) * ψ2 (i, j)) * hs2
    rw [e1', e2', hψ1, hψ2, mul_one, mul_one, ← Complex.ofReal_add, hsum, Complex.ofReal_one]
  · intro α a
    exact psd_fromBlocks (hA1 α a) (hA2 α a)
  · intro β b
    exact psd_fromBlocks (hB1 β b) (hB2 β b)
  · intro α
    rw [sum_fromBlocks, hAs1, hAs2, Matrix.fromBlocks_one]
  · intro β
    rw [sum_fromBlocks, hBs1, hBs2, Matrix.fromBlocks_one]
  · intro a b α β
    have hl : (((t1 • P1 + t2 • P2) a b α β : ℝ) : ℂ) =
        (t1 : ℂ) * ((P1 a b α β : ℝ) : ℂ) + (t2 : ℂ) * ((P2 a b α β : ℝ) : ℂ) := by
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      push_cast
      ring
    rw [hl, hP1, hP2, quad_expand, quad_expand, quad_expand]
    simp only [Fintype.sum_sum_type, ψ, Sum.elim_inl, Sum.elim_inr, star_zero, zero_mul, mul_zero,
      Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
      Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, Finset.sum_const_zero, add_zero, zero_add]
    congr 1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [star_mul']
      linear_combination (-(star (ψ1 (i, j)) * (A1 α a i i' * B1 β b j j' * ψ1 (i', j')))) * hs1
    · rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i' _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j' _ => ?_
      rw [star_mul']
      linear_combination (-(star (ψ2 (i, j)) * (A2 α a i i' * B2 β b j j' * ψ2 (i', j')))) * hs2


/-- Normalisation and no-signalling: the affine constraints of `C_ns`. -/
def LinNS (M N : ℕ) : Set (Behavior M N) :=
  {P | (∀ α β, ∑ a, ∑ b, P a b α β = 1) ∧
    (∀ b β α α', ∑ a, P a b α β = ∑ a, P a b α' β) ∧
    (∀ a α β β', ∑ b, P a b α β = ∑ b, P a b α β')}

theorem coord_continuous {M N : ℕ} (a b : Fin M) (α β : Fin N) :
    Continuous (fun P : Behavior M N => P a b α β) :=
  (continuous_apply β).comp ((continuous_apply α).comp ((continuous_apply b).comp (continuous_apply a)))

theorem LinNS_closed (M N : ℕ) : IsClosed (LinNS M N) := by
  have e : LinNS M N = {P : Behavior M N | ∀ α β, ∑ a, ∑ b, P a b α β = 1} ∩
      ({P : Behavior M N | ∀ b β α α', ∑ a, P a b α β = ∑ a, P a b α' β} ∩
        {P : Behavior M N | ∀ a α β β', ∑ b, P a b α β = ∑ b, P a b α β'}) := rfl
  rw [e]
  refine IsClosed.inter ?_ (IsClosed.inter ?_ ?_)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun α => isClosed_iInter fun β =>
      isClosed_eq (continuous_finsetSum _ fun a _ => continuous_finsetSum _ fun b _ =>
        coord_continuous a b α β) continuous_const
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun b => isClosed_iInter fun β => isClosed_iInter fun α =>
      isClosed_iInter fun α' =>
        isClosed_eq (continuous_finsetSum _ fun a _ => coord_continuous a b α β)
          (continuous_finsetSum _ fun a _ => coord_continuous a b α' β)
  · simp only [Set.ofPred_forall]
    exact isClosed_iInter fun a => isClosed_iInter fun α => isClosed_iInter fun β =>
      isClosed_iInter fun β' =>
        isClosed_eq (continuous_finsetSum _ fun b _ => coord_continuous a b α β)
          (continuous_finsetSum _ fun b _ => coord_continuous a b α β')

theorem sum_kron_left {ιA ιB β : Type} (s : Finset β) (f : β → Matrix ιA ιA ℂ)
    (B : Matrix ιB ιB ℂ) : ∑ a ∈ s, (f a ⊗ₖ B) = (∑ a ∈ s, f a) ⊗ₖ B := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.sum_mul]

theorem sum_kron_right {ιA ιB β : Type} (s : Finset β) (A : Matrix ιA ιA ℂ)
    (g : β → Matrix ιB ιB ℂ) : ∑ b ∈ s, (A ⊗ₖ g b) = A ⊗ₖ (∑ b ∈ s, g b) := by
  ext ⟨i, j⟩ ⟨i', j'⟩
  simp [Matrix.sum_apply, Matrix.kroneckerMap_apply, Finset.mul_sum]

theorem Cq_sub_LinNS (M N : ℕ) : Cq M N ⊆ LinNS M N := by
  rintro P ⟨dA, dB, ψ, MA, MB, hψ, hA, hB, hAs, hBs, hP⟩
  have hSa : ∀ b α β, ((∑ a, P a b α β : ℝ) : ℂ) =
      star ψ ⬝ᵥ (((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ MB β b) *ᵥ ψ) := by
    intro b α β
    rw [Complex.ofReal_sum]
    simp only [hP]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, sum_kron_left, hAs α]
  have hSb : ∀ a α β, ((∑ b, P a b α β : ℝ) : ℂ) =
      star ψ ⬝ᵥ ((MA α a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) *ᵥ ψ) := by
    intro a α β
    rw [Complex.ofReal_sum]
    simp only [hP]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, sum_kron_right, hBs β]
  refine ⟨fun α β => ?_, fun b β α α' => ?_, fun a α β β' => ?_⟩
  · apply Complex.ofReal_injective
    rw [Complex.ofReal_sum]
    simp only [hSb]
    rw [← dotProduct_sum, ← Matrix.sum_mulVec, sum_kron_left, hAs α,
      Matrix.one_kronecker_one, Matrix.one_mulVec, hψ, Complex.ofReal_one]
  · apply Complex.ofReal_injective
    rw [hSa, hSa]
  · apply Complex.ofReal_injective
    rw [hSb, hSb]

theorem Cqa_sub_LinNS (M N : ℕ) : Cqa M N ⊆ LinNS M N :=
  closure_minimal (Cq_sub_LinNS M N) (LinNS_closed M N)

theorem Cns_sub_LinNS (M N : ℕ) : Cns M N ⊆ LinNS M N := fun _ hP =>
  ⟨hP.1.2, hP.2.1, hP.2.2⟩

theorem Cqa_convex (M N : ℕ) : Convex ℝ (Cqa M N) := (Cq_convex M N).closure

theorem prod_mem_Cq {M N : ℕ} (pA pB : Fin N → Fin M → ℝ) (hA0 : ∀ α a, 0 ≤ pA α a)
    (hB0 : ∀ β b, 0 ≤ pB β b) (hA1 : ∀ α, ∑ a, pA α a = 1) (hB1 : ∀ β, ∑ b, pB β b = 1) :
    (fun a b α β => pA α a * pB β b : Behavior M N) ∈ Cq M N := by
  refine ⟨1, 1, fun _ => 1, fun α a => ((pA α a : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ),
    fun β b => ((pB β b : ℝ) : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [dotProduct]
  · intro α a
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (hA0 α a))
  · intro β b
    exact Matrix.PosSemidef.one.smul (Complex.zero_le_real.mpr (hB0 β b))
  · intro α
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hA1 α, Complex.ofReal_one, one_smul]
  · intro β
    rw [← Finset.sum_smul, ← Complex.ofReal_sum, hB1 β, Complex.ofReal_one, one_smul]
  · intro a b α β
    rw [quad_expand]
    simp


/-- The product box `P(a,b|α,β) = pA(a|α) pB(b|β)`. -/
def prodBox {M N : ℕ} (pA pB : Fin N → Fin M → ℝ) : Behavior M N :=
  fun a b α β => pA α a * pB β b

/-- Deterministic output `a₀` on input `α₀`, uniform output on the other inputs. -/
noncomputable def resp {M N : ℕ} (α₀ : Fin N) (a₀ : Fin M) (α : Fin N) (a : Fin M) : ℝ :=
  if α = α₀ then (if a = a₀ then 1 else 0) else 1 / (M : ℝ)

theorem resp_nonneg {M N : ℕ} (α₀ : Fin N) (a₀ : Fin M) (α : Fin N) (a : Fin M) :
    0 ≤ resp α₀ a₀ α a := by
  unfold resp; split_ifs <;> positivity

theorem resp_sum {M N : ℕ} (hM : (M : ℝ) ≠ 0) (α₀ : Fin N) (a₀ : Fin M) (α : Fin N) :
    ∑ a, resp α₀ a₀ α a = 1 := by
  unfold resp
  split_ifs
  · simp
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem G_entry {M N : ℕ} (hM : (M : ℝ) ≠ 0) (α₀ β₀ : Fin N) (W : Fin M → Fin M → ℝ)
    (hWa : ∀ b, ∑ a, W a b = 1 / (M : ℝ)) (hWb : ∀ a, ∑ b, W a b = 1 / (M : ℝ))
    (a b : Fin M) (α β : Fin N) :
    ∑ p : Fin M × Fin M, W p.1 p.2 * (resp α₀ p.1 α a * resp β₀ p.2 β b) =
      if α = α₀ ∧ β = β₀ then W a b else 1 / (M : ℝ) ^ 2 := by
  rw [Fintype.sum_prod_type]
  unfold resp
  by_cases hα : α = α₀ <;> by_cases hβ : β = β₀
  · simp only [hα, hβ, if_true, and_self]
    simp [mul_ite, ite_mul, Finset.sum_ite_eq, Finset.sum_ite_eq']
  · simp only [hα, hβ, if_true, if_false, and_false]
    simp only [mul_ite, ite_mul, one_mul, zero_mul, mul_zero]
    rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]
    rw [← Finset.sum_mul, hWb a]
    ring
  · simp only [hα, hβ, if_true, if_false, false_and]
    simp only [mul_ite, ite_mul, one_mul, zero_mul, mul_zero, mul_one, Finset.sum_ite_eq,
      Finset.sum_ite_eq', Finset.mem_univ, if_true]
    rw [← Finset.sum_mul, hWa b]
    ring
  · simp only [hα, hβ, if_false, false_and]
    have : ∀ x : Fin M, ∑ y : Fin M, W x y * (1 / (M : ℝ) * (1 / (M : ℝ))) =
        1 / (M : ℝ) * (1 / (M : ℝ) * (1 / (M : ℝ))) := by
      intro x; rw [← Finset.sum_mul, hWb x]
    simp only [this, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp

theorem near_mixed_mem_Cq {M N : ℕ} (hM : 1 ≤ M) (hN : 1 ≤ N) (D : Behavior M N)
    (hD0 : ∀ α β, ∑ a, ∑ b, D a b α β = 0)
    (hDa : ∀ b β α α', ∑ a, D a b α β = ∑ a, D a b α' β)
    (hDb : ∀ a α β β', ∑ b, D a b α β = ∑ b, D a b α β')
    (r : ℝ) (hr : ∀ a b α β, |D a b α β| ≤ r) (hrs : 9 * ((M : ℝ) ^ 2 * (N : ℝ) ^ 2) * r ≤ 1) :
    mixedBox M N + D ∈ Cq M N := by
  have hm : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
  have hn : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hm0 : (M : ℝ) ≠ 0 := by positivity
  have hn0 : (N : ℝ) ≠ 0 := by positivity
  let α₀ : Fin N := ⟨0, hN⟩
  let a₀ : Fin M := ⟨0, hM⟩
  let dA : Fin N → Fin M → ℝ := fun α a => ∑ b, D a b α α₀
  let dB : Fin N → Fin M → ℝ := fun β b => ∑ a, D a b α₀ β
  let C : Fin M → Fin M → Fin N → Fin N → ℝ := fun a b α β => D a b α β - dA α a / (M:ℝ) - dB β b / (M:ℝ)
  have F1 : ∀ a α β, ∑ b, D a b α β = dA α a := fun a α β => hDb a α β α₀
  have F2 : ∀ b α β, ∑ a, D a b α β = dB β b := fun b α β => hDa b β α α₀
  have F3 : ∀ α, ∑ a, dA α a = 0 := fun α => hD0 α α₀
  have F4 : ∀ β, ∑ b, dB β b = 0 := fun β => by
    simp only [dB]; rw [Finset.sum_comm]; exact hD0 α₀ β
  have F5 : ∀ a α β, ∑ b, C a b α β = 0 := by
    intro a α β
    simp only [C, Finset.sum_sub_distrib, F1, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, F4]
    field_simp
    ring
  have F6 : ∀ b α β, ∑ a, C a b α β = 0 := by
    intro b α β
    simp only [C, Finset.sum_sub_distrib, F2, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, ← Finset.sum_div, F3]
    field_simp
    ring
  have hr0 : 0 ≤ r := le_trans (abs_nonneg _) (hr a₀ a₀ α₀ α₀)
  have bdA : ∀ α a, |dA α a| ≤ (M:ℝ) * r := by
    intro α a
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun b _ => hr a b α α₀).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have bdB : ∀ β b, |dB β b| ≤ (M:ℝ) * r := by
    intro β b
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine (Finset.sum_le_sum fun a _ => hr a b α₀ β).trans ?_
    simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have bC : ∀ a b α β, |C a b α β| ≤ 3 * r := by
    intro a b α β
    have h1 := hr a b α β
    have h2 : |dA α a / (M:ℝ)| ≤ r := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (M:ℝ)), div_le_iff₀ (by positivity)]
      linarith [bdA α a]
    have h3 : |dB β b / (M:ℝ)| ≤ r := by
      rw [abs_div, abs_of_pos (by positivity : (0:ℝ) < (M:ℝ)), div_le_iff₀ (by positivity)]
      linarith [bdB β b]
    calc |C a b α β| = |D a b α β - dA α a / (M:ℝ) - dB β b / (M:ℝ)| := rfl
      _ ≤ |D a b α β| + |dA α a / (M:ℝ)| + |dB β b / (M:ℝ)| := by
          have := abs_sub (D a b α β - dA α a / (M:ℝ)) (dB β b / (M:ℝ))
          have := abs_sub (D a b α β) (dA α a / (M:ℝ))
          linarith
      _ ≤ 3 * r := by linarith
  -- the weights of the local model reproducing `C` at a single pair of inputs
  let W : Fin N → Fin N → Fin M → Fin M → ℝ := fun α' β' a' b' =>
    1 / (M:ℝ) ^ 2 + 3 * (N:ℝ) ^ 2 * C a' b' α' β'
  have hW0 : ∀ α' β' a' b', 0 ≤ W α' β' a' b' := by
    intro α' β' a' b'
    have hc := bC a' b' α' β'
    have hlow : -(3 * r) ≤ C a' b' α' β' := by linarith [neg_abs_le (C a' b' α' β')]
    have key : 9 * (N:ℝ) ^ 2 * r ≤ 1 / (M:ℝ) ^ 2 := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have : 3 * (N:ℝ) ^ 2 * C a' b' α' β' ≥ -(9 * (N:ℝ) ^ 2 * r) := by nlinarith [sq_nonneg (N:ℝ)]
    show 0 ≤ 1 / (M:ℝ) ^ 2 + 3 * (N:ℝ) ^ 2 * C a' b' α' β'
    linarith
  have hWa : ∀ α' β' b', ∑ a', W α' β' a' b' = 1 / (M:ℝ) := by
    intro α' β' b'
    simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, F6, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]
    field_simp
  have hWb : ∀ α' β' a', ∑ b', W α' β' a' b' = 1 / (M:ℝ) := by
    intro α' β' a'
    simp only [W, Finset.sum_add_distrib, ← Finset.mul_sum, F5, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, mul_zero, add_zero]
    field_simp
  have hW1 : ∀ α' β', ∑ p : Fin M × Fin M, W α' β' p.1 p.2 = 1 := by
    intro α' β'
    rw [Fintype.sum_prod_type]
    simp only [hWb, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  let G : Fin N → Fin N → Behavior M N := fun α' β' =>
    ∑ p : Fin M × Fin M, W α' β' p.1 p.2 • prodBox (resp α' p.1) (resp β' p.2)
  have hG : ∀ α' β', G α' β' ∈ Cq M N := fun α' β' =>
    (Cq_convex M N).sum_mem (fun p _ => hW0 α' β' p.1 p.2) (hW1 α' β')
      (fun p _ => prod_mem_Cq _ _ (resp_nonneg α' p.1) (resp_nonneg β' p.2)
        (resp_sum hm0 α' p.1) (resp_sum hm0 β' p.2))
  have hGe : ∀ α' β' a b α β, G α' β' a b α β =
      if α = α' ∧ β = β' then W α' β' a b else 1 / (M:ℝ) ^ 2 := by
    intro α' β' a b α β
    have := G_entry hm0 α' β' (W α' β') (hWa α' β') (hWb α' β') a b α β
    rw [← this]
    simp only [G, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, prodBox]
  let Q1 : Behavior M N := ∑ p : Fin N × Fin N, (1 / (N:ℝ) ^ 2) • G p.1 p.2
  have hQ1 : Q1 ∈ Cq M N := by
    refine (Cq_convex M N).sum_mem (fun p _ => by positivity) ?_ (fun p _ => hG p.1 p.2)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    field_simp
  have hQ1e : ∀ a b α β, Q1 a b α β = 1 / (M:ℝ) ^ 2 + 3 * C a b α β := by
    intro a b α β
    simp only [Q1, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hGe]
    have hsplit : ∀ p : Fin N × Fin N, 1 / (N:ℝ) ^ 2 * (if α = p.1 ∧ β = p.2 then W p.1 p.2 a b
        else 1 / (M:ℝ) ^ 2) = 1 / (N:ℝ) ^ 2 * (1 / (M:ℝ) ^ 2) +
          (if p = (α, β) then 3 * C a b p.1 p.2 else 0) := by
      intro p
      by_cases h : p = (α, β)
      · subst h
        simp only [and_self, if_true, W]
        field_simp
      · have h' : ¬ (α = p.1 ∧ β = p.2) := by
          rintro ⟨h1, h2⟩; exact h (Prod.ext h1.symm h2.symm)
        simp only [h', h, if_false, add_zero]
    simp only [hsplit, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ, if_true,
      Finset.sum_const, Finset.card_univ, Fintype.card_prod, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    field_simp
  have hpA0 : ∀ α a, 0 ≤ 1 / (M:ℝ) + 3 * dA α a := by
    intro α a
    have h1 := bdA α a
    have hlow : -((M:ℝ) * r) ≤ dA α a := by linarith [neg_abs_le (dA α a)]
    have key : 3 * ((M:ℝ) * r) ≤ 1 / (M:ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hpB0 : ∀ β b, 0 ≤ 1 / (M:ℝ) + 3 * dB β b := by
    intro β b
    have h1 := bdB β b
    have hlow : -((M:ℝ) * r) ≤ dB β b := by linarith [neg_abs_le (dB β b)]
    have key : 3 * ((M:ℝ) * r) ≤ 1 / (M:ℝ) := by
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    linarith
  have hunif : ∀ (x : Fin N), ∑ _a : Fin M, 1 / (M:ℝ) = 1 := by
    intro x
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
  let Q2 : Behavior M N := prodBox (fun α a => 1 / (M:ℝ) + 3 * dA α a) (fun _ _ => 1 / (M:ℝ))
  let Q3 : Behavior M N := prodBox (fun _ _ => 1 / (M:ℝ)) (fun β b => 1 / (M:ℝ) + 3 * dB β b)
  have hQ2 : Q2 ∈ Cq M N := by
    refine prod_mem_Cq _ _ hpA0 (fun _ _ => by positivity) (fun α => ?_) hunif
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F3, mul_zero, add_zero]
    exact hunif α
  have hQ3 : Q3 ∈ Cq M N := by
    refine prod_mem_Cq _ _ (fun _ _ => by positivity) hpB0 hunif (fun β => ?_)
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, F4, mul_zero, add_zero]
    exact hunif β
  have h23 : (1 / 2 : ℝ) • Q2 + (1 / 2 : ℝ) • Q3 ∈ Cq M N :=
    Cq_convex M N hQ2 hQ3 (by norm_num) (by norm_num) (by norm_num)
  have hQ : (1 / 3 : ℝ) • Q1 + (2 / 3 : ℝ) • ((1 / 2 : ℝ) • Q2 + (1 / 2 : ℝ) • Q3) ∈ Cq M N :=
    Cq_convex M N hQ1 h23 (by norm_num) (by norm_num) (by norm_num)
  convert hQ using 1
  funext a b α β
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, hQ1e, Q2, Q3, prodBox, mixedBox, C]
  field_simp
  ring


/-- The robustness radius `R(M, N) = 1/(9 (M+1)² (N+1)²)`. -/
noncomputable def Rad (M N : ℕ) : ℚ :=
  ((1 : ℤ) : ℚ) / ((9 * (M + 1) * (M + 1) * (N + 1) * (N + 1) : ℕ) : ℚ)

theorem rad_computable : Computable₂ Rad := by
  have h1 : Primrec (fun p : ℕ × ℕ => p.1 + 1) := Primrec.succ.comp Primrec.fst
  have h2 : Primrec (fun p : ℕ × ℕ => p.2 + 1) := Primrec.succ.comp Primrec.snd
  have hd : Primrec (fun p : ℕ × ℕ => 9 * (p.1 + 1) * (p.1 + 1) * (p.2 + 1) * (p.2 + 1)) :=
    Primrec.nat_mul.comp (Primrec.nat_mul.comp (Primrec.nat_mul.comp
      (Primrec.nat_mul.comp (Primrec.const 9) h1) h1) h2) h2
  exact OAI.BalancedTransport.Effectivity.computable_rat_of_parts (Computable.const 1) hd.to_comp
    (fun p => by positivity)

theorem rad_pos (M N : ℕ) : 0 < Rad M N := by
  unfold Rad; positivity

theorem rad_real (M N : ℕ) : ((Rad M N : ℚ) : ℝ) =
    1 / (9 * ((M : ℝ) + 1) * ((M : ℝ) + 1) * ((N : ℝ) + 1) * ((N : ℝ) + 1)) := by
  unfold Rad
  push_cast
  ring

theorem rad_small (M N : ℕ) : 9 * ((M : ℝ) ^ 2 * (N : ℝ) ^ 2) * ((Rad M N : ℚ) : ℝ) ≤ 1 := by
  rw [rad_real]
  have hM : (0 : ℝ) ≤ M := Nat.cast_nonneg M
  have hN : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  rw [mul_one_div, div_le_one (by positivity)]
  have h1 : (M : ℝ) ^ 2 ≤ ((M : ℝ) + 1) * ((M : ℝ) + 1) := by nlinarith
  have h2 : (N : ℝ) ^ 2 ≤ ((N : ℝ) + 1) * ((N : ℝ) + 1) := by nlinarith
  have := mul_le_mul h1 h2 (by positivity) (by positivity)
  nlinarith

theorem boxNorm_entry_le {M N : ℕ} (Q : Behavior M N) (a b : Fin M) (α β : Fin N) :
    |Q a b α β| ≤ boxNorm Q := by
  unfold boxNorm
  have h1 : |Q a b α β| ≤ ∑ a', ∑ b', |Q a' b' α β| := by
    have h3 := Finset.single_le_sum (f := fun a' => ∑ b', |Q a' b' α β|)
      (fun a' _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ a)
    have h2 := Finset.single_le_sum (f := fun b' => |Q a b' α β|) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)
    exact h2.trans h3
  refine h1.trans ?_
  refine le_trans ?_ (le_ciSup (f := fun α' => ⨆ β', ∑ a', ∑ b', |Q a' b' α' β'|)
    (Set.finite_range _).bddAbove α)
  exact le_ciSup (f := fun β' => ∑ a', ∑ b', |Q a' b' α β'|) (Set.finite_range _).bddAbove β

end L42Aux

open L42Aux in
theorem solution :
    ∃ R : ℕ → ℕ → ℚ, Computable₂ R ∧ ∀ M N : ℕ, 0 < R M N ∧
      ∀ P ∈ Cqa M N, ∀ μ : ℝ, 0 ≤ μ → μ ≤ 1 →
        ∀ Pt ∈ Cns M N,
          boxNorm ((1 - μ) • P + μ • mixedBox M N - Pt) ≤ μ * (R M N : ℝ) → Pt ∈ Cqa M N := by
  refine ⟨Rad, rad_computable, fun M N => ⟨rad_pos M N, ?_⟩⟩
  intro P hP μ hμ0 hμ1 Pt hPt hnorm
  rcases Nat.eq_zero_or_pos N with hN0 | hN
  · subst hN0
    apply subset_closure
    exact ⟨1, 1, fun _ => 1, fun α => Fin.elim0 α, fun β => Fin.elim0 β, by simp [dotProduct],
      fun α => Fin.elim0 α, fun β => Fin.elim0 β, fun α => Fin.elim0 α, fun β => Fin.elim0 β,
      fun _ _ α => Fin.elim0 α⟩
  have hPl := Cqa_sub_LinNS M N hP
  rcases Nat.eq_zero_or_pos M with hM0 | hM
  · exfalso
    subst hM0
    have := hPl.1 ⟨0, hN⟩ ⟨0, hN⟩
    simp at this
  have hPtl := Cns_sub_LinNS M N hPt
  set R : ℝ := ((Rad M N : ℚ) : ℝ) with hRdef
  have hentry : ∀ a b α β, |((1 - μ) • P + μ • mixedBox M N - Pt) a b α β| ≤ μ * R :=
    fun a b α β => (boxNorm_entry_le _ a b α β).trans hnorm
  rcases eq_or_lt_of_le hμ0 with hμ | hμpos
  · -- `μ = 0`: then `Pt = P`
    subst hμ
    have hPt' : Pt = P := by
      funext a b α β
      have h := hentry a b α β
      simp only [zero_mul, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, sub_zero,
        one_mul, zero_mul, add_zero] at h
      have := abs_nonneg (P a b α β - Pt a b α β)
      have h0 : P a b α β - Pt a b α β = 0 := abs_eq_zero.mp (le_antisymm h this)
      linarith
    rw [hPt']
    exact hP
  · -- `μ > 0`
    have hMr : (1 : ℝ) ≤ M := by exact_mod_cast hM
    let D : Behavior M N := fun a b α β =>
      (1 / μ) * (Pt a b α β - (1 - μ) * P a b α β - μ * (1 / (M : ℝ) ^ 2))
    have hmixsum : ∑ _a : Fin M, ∑ _b : Fin M, (1 / (M : ℝ) ^ 2) = 1 := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      field_simp
    have hD0 : ∀ α β, ∑ a, ∑ b, D a b α β = 0 := by
      intro α β
      simp only [D, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hPtl.1 α β, hPl.1 α β, hmixsum]
      ring
    have hDa : ∀ b β α α', ∑ a, D a b α β = ∑ a, D a b α' β := by
      intro b β α α'
      simp only [D, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hPtl.2.1 b β α α', hPl.2.1 b β α α']
    have hDb : ∀ a α β β', ∑ b, D a b α β = ∑ b, D a b α β' := by
      intro a α β β'
      simp only [D, ← Finset.mul_sum, Finset.sum_sub_distrib]
      rw [hPtl.2.2 a α β β', hPl.2.2 a α β β']
    have hDr : ∀ a b α β, |D a b α β| ≤ R := by
      intro a b α β
      have h := hentry a b α β
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixedBox] at h
      have e : D a b α β = -(1 / μ) * ((1 - μ) * P a b α β + μ * (1 / (M : ℝ) ^ 2) - Pt a b α β) := by
        simp only [D]; ring
      rw [e, abs_mul, abs_neg, abs_of_pos (by positivity : (0:ℝ) < 1 / μ)]
      rw [one_div_mul_eq_div, div_le_iff₀ hμpos]
      linarith
    have hQ : mixedBox M N + D ∈ Cq M N :=
      near_mixed_mem_Cq hM hN D hD0 hDa hDb R hDr (rad_small M N)
    have hPt_eq : Pt = (1 - μ) • P + μ • (mixedBox M N + D) := by
      funext a b α β
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, mixedBox, D]
      field_simp
      ring
    rw [hPt_eq]
    exact Cqa_convex M N hP (subset_closure hQ) (by linarith) hμ0 (by ring)
