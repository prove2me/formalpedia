-- Prove2me | solution 1 for HaagEntropic.eq_20
-- status  : ACCEPTED   (prove)
-- author  : @wurtle
-- created : 2026-12-18T09:32:59.816493+00:00
-- url     : https://prove2.me/submissions/b9c3783f-a556-43a1-aa15-7af143122b03

import Mathlib
import Definitions.hex_18.hex_c8.Def_HaagEntropic_Spin
import Definitions.hex_7e.hex_9c.Def_HaagEntropic_Chain
import Theorems.hex_17.hex_14.Thm_VonNeumann_strongSubadditivity_of_state
import Theorems.hex_46.hex_a9.Thm_VonNeumann_vonNeumannEntropy_def
import Theorems.hex_1e.hex_fe.Thm_VonNeumann_traceOutLeft_map
import Theorems.hex_b3.hex_8a.Thm_VonNeumann_traceOutRight_map
import Theorems.hex_bc.hex_7c.Thm_TensorCFC_cfc_real_apply_eigenvector
import Theorems.hex_7c.hex_8d.Thm_TensorCFC_mem_spectrum_real_of_eigenvector

open TensorProduct
open scoped ComplexOrder Matrix

namespace W63E20

section RankOne

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The rank-one operator `|u⟩⟨v|`, `x ↦ ⟪v, x⟫ u`. -/
noncomputable def ro (u v : E) : E →ₗ[ℂ] E := (innerₛₗ ℂ v).smulRight u

theorem ro_apply (u v x : E) : ro u v x = (inner ℂ v x) • u := by
  simp [ro]

theorem trace_ro [FiniteDimensional ℂ E] (u v : E) :
    LinearMap.trace ℂ E (ro u v) = inner ℂ v u := by
  rw [ro, LinearMap.trace_smulRight]
  simp

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]

theorem map_ro_ro (u v : E) (u' v' : F) :
    TensorProduct.map (ro u v) (ro u' v') = ro (u ⊗ₜ[ℂ] u') (v ⊗ₜ[ℂ] v') := by
  apply TensorProduct.ext'
  intro x y
  rw [TensorProduct.map_tmul, ro_apply, ro_apply, ro_apply, TensorProduct.inner_tmul,
    TensorProduct.smul_tmul_smul]

/-- The operator with matrix `N` in the orthonormal basis `b`: `Σ_{ij} N_{ij} |b_i⟩⟨b_j|`. -/
noncomputable def opOf {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (N : Matrix ι ι ℂ) :
    E →ₗ[ℂ] E :=
  ∑ i, ∑ j, N i j • ro (b i) (b j)

theorem opOf_apply {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E) (N : Matrix ι ι ℂ)
    (x : E) : opOf b N x = ∑ i, ∑ j, (N i j * inner ℂ (b j) x) • b i := by
  simp only [opOf, LinearMap.sum_apply, LinearMap.smul_apply, ro_apply, smul_smul]

theorem repr_opOf {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E)
    (N : Matrix ι ι ℂ) (x : E) (k : ι) :
    (b.repr (opOf b N x)).ofLp k = (N.mulVec (b.repr x).ofLp) k := by
  rw [OrthonormalBasis.repr_apply_apply, opOf_apply]
  simp only [inner_sum, inner_smul_right, OrthonormalBasis.inner_eq_ite, mul_ite, mul_one,
    mul_zero, Matrix.mulVec, dotProduct, OrthonormalBasis.repr_apply_apply]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true]

theorem opOf_isSymmetric {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℂ E)
    (N : Matrix ι ι ℂ) (hN : N.IsHermitian) : (opOf b N).IsSymmetric := by
  intro x y
  rw [opOf_apply, opOf_apply]
  simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right, map_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  have h1 : (starRingEnd ℂ) (N j i) = N i j := by
    have := hN.apply i j
    simpa using this
  rw [h1, inner_conj_symm]
  ring

theorem trace_opOf [FiniteDimensional ℂ E] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (N : Matrix ι ι ℂ) :
    LinearMap.trace ℂ E (opOf b N) = N.trace := by
  simp only [opOf, map_sum, map_smul, trace_ro, OrthonormalBasis.inner_eq_ite, smul_eq_mul,
    mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true, Matrix.trace,
    Matrix.diag]

theorem opOf_isPositive {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℂ E)
    (N : Matrix ι ι ℂ) (hN : N.PosSemidef) : (opOf b N).IsPositive := by
  refine ⟨opOf_isSymmetric b N hN.1, fun x => ?_⟩
  have hsymm := opOf_isSymmetric b N hN.1
  have key : inner ℂ x (opOf b N x) = star (b.repr x).ofLp ⬝ᵥ N.mulVec (b.repr x).ofLp := by
    rw [← b.repr.inner_map_map x (opOf b N x), PiLp.inner_apply]
    simp only [dotProduct, Pi.star_apply]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [repr_opOf]
    simp [mul_comm]
  have h := hN.dotProduct_mulVec_nonneg (b.repr x).ofLp
  rw [← key] at h
  rw [hsymm x x]
  exact (Complex.nonneg_iff.mp h).1

end RankOne

section Entropy

open QuantumState

theorem opOf_eigen {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ E) (N : Matrix ι ι ℂ) (hN : N.IsHermitian) (k : ι) :
    opOf b N ((hN.eigenvectorBasis.map b.repr.symm) k) =
      ((hN.eigenvalues k : ℝ) : ℂ) • (hN.eigenvectorBasis.map b.repr.symm) k := by
  apply b.repr.injective
  ext l
  rw [repr_opOf, OrthonormalBasis.map_apply, LinearIsometryEquiv.apply_symm_apply,
    hN.mulVec_eigenvectorBasis, map_smul, LinearIsometryEquiv.apply_symm_apply]
  simp [Complex.real_smul]

theorem vnE_opOf {ℋ : Type} [Qudit ℋ] [Nontrivial ℋ] {ι : Type} [Fintype ι] [DecidableEq ι]
    (b : OrthonormalBasis ι ℂ ℋ) (N : Matrix ι ι ℂ) (hN : N.IsHermitian) :
    VonNeumann.vonNeumannEntropy (opOf b N) = ∑ k, Real.negMulLog (hN.eigenvalues k) := by
  set w : OrthonormalBasis ι ℂ ℋ := hN.eigenvectorBasis.map b.repr.symm with hw_def
  have hw : ∀ k, opOf b N (w k) = ((hN.eigenvalues k : ℝ) : ℂ) • w k := fun k =>
    opOf_eigen b N hN k
  rw [VonNeumann.vonNeumannEntropy_def]
  set A : ℋ →L[ℂ] ℋ := (opOf b N).toContinuousLinearMap with hA_def
  have hAsa : IsSelfAdjoint A := by
    rw [ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric, hA_def,
      LinearMap.coe_toContinuousLinearMap]
    exact opOf_isSymmetric b N hN
  have hAw : ∀ k, A (w k) = ((hN.eigenvalues k : ℝ) : ℂ) • w k := fun k => by
    rw [hA_def, LinearMap.coe_toContinuousLinearMap']
    exact hw k
  have hlog : ∀ k, cfc Real.log A (w k) = ((Real.log (hN.eigenvalues k) : ℝ) : ℂ) • w k := by
    intro k
    have hspec := TensorCFC.mem_spectrum_real_of_eigenvector (w.orthonormal.ne_zero k) (hAw k)
    exact TensorCFC.cfc_real_apply_eigenvector hAsa Real.log (hAw k) hspec
  have htr : (Tr ((A * CFC.log A : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) : ℂ) =
      ∑ k, (((hN.eigenvalues k * Real.log (hN.eigenvalues k) : ℝ)) : ℂ) := by
    show LinearMap.trace ℂ ℋ ((A * CFC.log A : ℋ →L[ℂ] ℋ) : ℋ →ₗ[ℂ] ℋ) = _
    rw [LinearMap.trace_eq_sum_inner _ w]
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [ContinuousLinearMap.coe_coe, ContinuousLinearMap.mul_apply]
    have h1 : CFC.log A (w k) = ((Real.log (hN.eigenvalues k) : ℝ) : ℂ) • w k := hlog k
    rw [h1, map_smul, hAw k, smul_smul, inner_smul_right, w.inner_eq_ite k k, if_pos rfl,
      mul_one]
    push_cast
    ring
  rw [htr, Complex.re_sum]
  simp only [Complex.ofReal_re, Real.negMulLog, Finset.sum_neg_distrib]
  simp [neg_mul]

end Entropy

section PartialTrace

open QuantumState

variable {ℋ₁ ℋ₂ ℋ₃ : Type} [Qudit ℋ₁] [Qudit ℋ₂] [Qudit ℋ₃]
variable {ι₁ ι₂ ι₃ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
  [DecidableEq ι₁] [DecidableEq ι₂] [DecidableEq ι₃]

theorem opOf_tensor_eq (b₁ : OrthonormalBasis ι₁ ℂ ℋ₁) (b₂ : OrthonormalBasis ι₂ ℂ ℋ₂)
    (N : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) :
    opOf (b₁.tensorProduct b₂) N = ∑ i, ∑ j, ∑ i', ∑ j',
      N (i, j) (i', j') • TensorProduct.map (ro (b₁ i) (b₁ i')) (ro (b₂ j) (b₂ j')) := by
  simp only [opOf, Fintype.sum_prod_type, OrthonormalBasis.tensorProduct_apply, map_ro_ro]

theorem traceOutLeft_opOf (b₁ : OrthonormalBasis ι₁ ℂ ℋ₁) (b₂ : OrthonormalBasis ι₂ ℂ ℋ₂)
    (N : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) :
    QuantumChannel.traceOutLeft (opOf (b₁.tensorProduct b₂) N) =
      opOf b₂ (fun j j' => ∑ i, N (i, j) (i, j')) := by
  rw [opOf_tensor_eq]
  simp only [map_sum, map_smul, VonNeumann.traceOutLeft_map, Tr, trace_ro,
    OrthonormalBasis.inner_eq_ite, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [opOf, Finset.sum_smul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]

theorem traceOutRight_opOf (b₁ : OrthonormalBasis ι₁ ℂ ℋ₁) (b₂ : OrthonormalBasis ι₂ ℂ ℋ₂)
    (N : Matrix (ι₁ × ι₂) (ι₁ × ι₂) ℂ) :
    QuantumChannel.traceOutRight (opOf (b₁.tensorProduct b₂) N) =
      opOf b₁ (fun i i' => ∑ j, N (i, j) (i', j)) := by
  rw [opOf_tensor_eq]
  simp only [map_sum, map_smul, VonNeumann.traceOutRight_map, Tr, trace_ro,
    OrthonormalBasis.inner_eq_ite, ite_smul, one_smul, zero_smul, smul_ite, smul_zero,
    Finset.sum_ite_irrel, Finset.sum_const_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true]
  simp only [opOf, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]

theorem traceOutThird_map (P : ℋ₁ →ₗ[ℂ] ℋ₁) (Q : ℋ₂ →ₗ[ℂ] ℋ₂) (R : ℋ₃ →ₗ[ℂ] ℋ₃) :
    QuantumChannel.traceOutThird (TensorProduct.map P (TensorProduct.map Q R)) =
      Tr R • TensorProduct.map P Q := by
  have h : QuantumChannel.conjugateEnd (TensorProduct.assoc ℂ ℋ₁ ℋ₂ ℋ₃).symm
      (TensorProduct.map P (TensorProduct.map Q R)) = TensorProduct.map (TensorProduct.map P Q) R := by
    apply TensorProduct.ext_threefold
    intro x y z
    simp [QuantumChannel.conjugateEnd]
  rw [QuantumChannel.traceOutThird, LinearMap.comp_apply, h, VonNeumann.traceOutRight_map]

theorem traceOutThird_opOf (b₁ : OrthonormalBasis ι₁ ℂ ℋ₁) (b₂ : OrthonormalBasis ι₂ ℂ ℋ₂)
    (b₃ : OrthonormalBasis ι₃ ℂ ℋ₃) (N : Matrix (ι₁ × (ι₂ × ι₃)) (ι₁ × (ι₂ × ι₃)) ℂ) :
    QuantumChannel.traceOutThird (opOf (b₁.tensorProduct (b₂.tensorProduct b₃)) N) =
      opOf (b₁.tensorProduct b₂) (fun p p' => ∑ k, N (p.1, (p.2, k)) (p'.1, (p'.2, k))) := by
  rw [opOf_tensor_eq b₁ (b₂.tensorProduct b₃)]
  erw [opOf_tensor_eq b₁ b₂]
  simp only [Fintype.sum_prod_type, OrthonormalBasis.tensorProduct_apply, ← map_ro_ro, map_sum,
    map_smul, traceOutThird_map, Tr, trace_ro, OrthonormalBasis.inner_eq_ite, ite_smul, one_smul,
    zero_smul, smul_ite, smul_zero, Finset.sum_ite_irrel, Finset.sum_const_zero,
    Finset.sum_ite_eq', Finset.mem_univ, if_true, Finset.sum_smul]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i' _ => ?_)
  rw [Finset.sum_comm]

end PartialTrace

section Density

open HaagEntropic

variable {d : ℕ}

theorem dm_expand (ω : QLState ℤ d) (S : Finset ℤ) (Y : LocalAlg d S) :
    ω.val S Y = ∑ α, ∑ β, Y α β * densityMatrix ω S β α := by
  conv_lhs => rw [Matrix.matrix_eq_sum_single Y]
  simp only [map_sum]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
  have h : Matrix.single α β (Y α β) = Y α β • Matrix.single α β (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  rw [h, map_smul, smul_eq_mul]
  rfl

theorem pos' (ω : QLState ℤ d) (S : Finset ℤ) (X : LocalAlg d S) :
    0 ≤ ω.val S (Xᴴ * X) := by
  convert ω.pos S X

theorem val_conjTranspose (ω : QLState ℤ d) (S : Finset ℤ) (Y : LocalAlg d S) :
    ω.val S Yᴴ = star (ω.val S Y) := by
  have h1 := pos' ω S (1 + Y)
  have h2 := pos' ω S (1 + Complex.I • Y)
  have hY := pos' ω S Y
  have hone := ω.unital S
  have e1 : (1 + Y)ᴴ * (1 + Y) = 1 + Y + Yᴴ + Yᴴ * Y := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one]
    noncomm_ring
  have e2 : (1 + Complex.I • Y)ᴴ * (1 + Complex.I • Y) =
      1 + Complex.I • Y + (-Complex.I) • Yᴴ + Yᴴ * Y := by
    rw [Matrix.conjTranspose_add, Matrix.conjTranspose_one, Matrix.conjTranspose_smul]
    have hI : star Complex.I = -Complex.I := by simp [Complex.star_def]
    rw [hI]
    simp only [add_mul, mul_add, one_mul, mul_one, Matrix.smul_mul, Matrix.mul_smul, smul_smul]
    have hII : Complex.I * -Complex.I = 1 := by simp
    rw [hII, one_smul]
    abel
  rw [e1, map_add, map_add, map_add, hone] at h1
  rw [e2, map_add, map_add, map_add, map_smul, map_smul, hone] at h2
  rw [Complex.nonneg_iff] at h1 h2 hY
  apply Complex.ext
  · simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im] at h1 h2 hY
    simp only [Complex.star_def, Complex.conj_re]
    linarith [h1.2, h2.2, hY.2]
  · simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im, smul_eq_mul,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.neg_re,
      Complex.neg_im] at h1 h2 hY
    simp only [Complex.star_def, Complex.conj_im]
    linarith [h1.2, h2.2, hY.2]

theorem dm_isHermitian (ω : QLState ℤ d) (S : Finset ℤ) : (densityMatrix ω S).IsHermitian := by
  refine Matrix.IsHermitian.ext (fun σ τ => ?_)
  show star (ω.val S (Matrix.single σ τ 1)) = ω.val S (Matrix.single τ σ 1)
  rw [← val_conjTranspose, Matrix.conjTranspose_single, star_one]

theorem dm_trace (ω : QLState ℤ d) (S : Finset ℤ) : (densityMatrix ω S).trace = 1 := by
  have h := dm_expand ω S 1
  rw [ω.unital S] at h
  rw [h]
  simp only [Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true, Matrix.trace, Matrix.diag]

theorem dm_posSemidef (ω : QLState ℤ d) (S : Finset ℤ) (hne : Nonempty (S → Fin d)) :
    (densityMatrix ω S).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (dm_isHermitian ω S) (fun c => ?_)
  obtain ⟨i0⟩ := hne
  let X : LocalAlg d S := Matrix.vecMulVec (Pi.single i0 1) (star c)
  have hXX : Xᴴ * X = Matrix.vecMulVec c (star c) := by
    ext α β
    simp only [X, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.vecMulVec_apply,
      Pi.single_apply, star_mul', star_star, Pi.star_apply]
    simp
  have h := pos' ω S X
  rw [hXX, dm_expand] at h
  convert h using 1
  simp only [dotProduct, Matrix.mulVec, Matrix.vecMulVec_apply, Pi.star_apply, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun α _ => Finset.sum_congr rfl (fun β _ => ?_))
  ring

end Density

section Glue

open HaagEntropic

variable {d : ℕ}

/-- Splitting a configuration on `S = T ⊔ U` into its restrictions to `T` and `U`. -/
noncomputable def glueEquiv (T U S : Finset ℤ) (hT : T ⊆ S) (hU : U ⊆ S) (hdisj : Disjoint T U)
    (hcov : ∀ x ∈ S, x ∈ T ∨ x ∈ U) : (S → Fin d) ≃ (T → Fin d) × (U → Fin d) where
  toFun α := (fun t => α ⟨t.1, hT t.2⟩, fun u => α ⟨u.1, hU u.2⟩)
  invFun p := fun s =>
    if h : s.1 ∈ T then p.1 ⟨s.1, h⟩ else p.2 ⟨s.1, (hcov s.1 s.2).resolve_left h⟩
  left_inv α := by
    funext s
    by_cases h : s.1 ∈ T
    · simp [h]
    · simp [h]
  right_inv p := by
    obtain ⟨σ, τ⟩ := p
    refine Prod.ext ?_ ?_
    · funext t
      simp [t.2]
    · funext u
      have hu : u.1 ∉ T := fun h => Finset.disjoint_left.mp hdisj h u.2
      simp [hu]

theorem glueEquiv_symm_apply (T U S : Finset ℤ) (hT : T ⊆ S) (hU : U ⊆ S) (hdisj : Disjoint T U)
    (hcov : ∀ x ∈ S, x ∈ T ∨ x ∈ U) (p : (T → Fin d) × (U → Fin d)) (s : S) :
    (glueEquiv T U S hT hU hdisj hcov).symm p s =
      if h : s.1 ∈ T then p.1 ⟨s.1, h⟩ else p.2 ⟨s.1, (hcov s.1 s.2).resolve_left h⟩ := rfl

theorem embed_single_glue (T U S : Finset ℤ) (hT : T ⊆ S) (hU : U ⊆ S) (hdisj : Disjoint T U)
    (hcov : ∀ x ∈ S, x ∈ T ∨ x ∈ U) (σ σ' : T → Fin d) :
    embed hT (Matrix.single σ' σ (1 : ℂ)) =
      ∑ x : U → Fin d, Matrix.single ((glueEquiv T U S hT hU hdisj hcov).symm (σ', x))
        ((glueEquiv T U S hT hU hdisj hcov).symm (σ, x)) (1 : ℂ) := by
  set e := glueEquiv (d := d) T U S hT hU hdisj hcov with he
  ext α β
  obtain ⟨⟨a1, a2⟩, rfl⟩ := e.symm.surjective α
  obtain ⟨⟨b1, b2⟩, rfl⟩ := e.symm.surjective β
  rw [Matrix.sum_apply]
  simp only [Matrix.single_apply, e.symm.injective.eq_iff, Prod.mk.injEq]
  have hres1 : (fun t : T => e.symm (a1, a2) ⟨t.1, hT t.2⟩) = a1 :=
    congrArg Prod.fst (e.apply_symm_apply (a1, a2))
  have hres2 : (fun t : T => e.symm (b1, b2) ⟨t.1, hT t.2⟩) = b1 :=
    congrArg Prod.fst (e.apply_symm_apply (b1, b2))
  have hcond : (∀ y : S, y.1 ∉ T → e.symm (a1, a2) y = e.symm (b1, b2) y) ↔ a2 = b2 := by
    constructor
    · intro h
      funext u
      have hu : u.1 ∉ T := fun h' => Finset.disjoint_left.mp hdisj h' u.2
      have := h ⟨u.1, hU u.2⟩ hu
      rw [he, glueEquiv_symm_apply, glueEquiv_symm_apply, dif_neg hu, dif_neg hu] at this
      exact this
    · rintro rfl y hy
      rw [he, glueEquiv_symm_apply, glueEquiv_symm_apply, dif_neg hy, dif_neg hy]
  unfold embed
  rw [hres1, hres2]
  simp only [Matrix.single_apply, hcond]
  by_cases h1 : σ' = a1
  · by_cases h2 : σ = b1
    · by_cases h3 : a2 = b2
      · subst h1 h2 h3
        simp
      · have hz : ∀ x : U → Fin d, ¬((σ' = a1 ∧ x = a2) ∧ σ = b1 ∧ x = b2) := by
          rintro x ⟨⟨_, hx1⟩, _, hx2⟩
          exact h3 (hx1 ▸ hx2)
        rw [Finset.sum_eq_zero (fun x _ => if_neg (hz x))]
        simp [h3]
    · simp [h1, h2]
  · simp [h1]

theorem dm_marg_left (ω : QLState ℤ d) (T U S : Finset ℤ) (hT : T ⊆ S) (hU : U ⊆ S)
    (hdisj : Disjoint T U) (hcov : ∀ x ∈ S, x ∈ T ∨ x ∈ U) (σ σ' : T → Fin d) :
    densityMatrix ω T σ σ' = ∑ x : U → Fin d,
      densityMatrix ω S ((glueEquiv T U S hT hU hdisj hcov).symm (σ, x))
        ((glueEquiv T U S hT hU hdisj hcov).symm (σ', x)) := by
  show ω.val T (Matrix.single σ' σ 1) = _
  rw [← ω.compat T S hT, embed_single_glue T U S hT hU hdisj hcov, map_sum]
  rfl

theorem glue_swap (T U S : Finset ℤ) (hT : T ⊆ S) (hU : U ⊆ S) (hdisj : Disjoint T U)
    (hcov : ∀ x ∈ S, x ∈ T ∨ x ∈ U) (x : T → Fin d) (τ : U → Fin d) :
    (glueEquiv U T S hU hT hdisj.symm (fun s hs => (hcov s hs).symm)).symm (τ, x) =
      (glueEquiv T U S hT hU hdisj hcov).symm (x, τ) := by
  funext s
  rw [glueEquiv_symm_apply, glueEquiv_symm_apply]
  by_cases hsT : s.1 ∈ T
  · have hsU : s.1 ∉ U := fun h => Finset.disjoint_left.mp hdisj hsT h
    rw [dif_neg hsU, dif_pos hsT]
  · have hsU : s.1 ∈ U := (hcov s.1 s.2).resolve_left hsT
    rw [dif_pos hsU, dif_neg hsT]

theorem dm_marg_right (ω : QLState ℤ d) (T U S : Finset ℤ) (hT : T ⊆ S) (hU : U ⊆ S)
    (hdisj : Disjoint T U) (hcov : ∀ x ∈ S, x ∈ T ∨ x ∈ U) (τ τ' : U → Fin d) :
    densityMatrix ω U τ τ' = ∑ x : T → Fin d,
      densityMatrix ω S ((glueEquiv T U S hT hU hdisj hcov).symm (x, τ))
        ((glueEquiv T U S hT hU hdisj hcov).symm (x, τ')) := by
  rw [dm_marg_left ω U T S hU hT hdisj.symm (fun s hs => (hcov s hs).symm) τ τ']
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [glue_swap T U S hT hU hdisj hcov x τ, glue_swap T U S hT hU hdisj hcov x τ']

end Glue

section SSA

open HaagEntropic QuantumState

variable {d : ℕ}

theorem nontrivial_of_onb {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] {ι : Type*}
    [Fintype ι] [Nonempty ι] (b : OrthonormalBasis ι ℂ E) : Nontrivial E :=
  ⟨⟨b (Classical.arbitrary ι), 0, b.orthonormal.ne_zero _⟩⟩

theorem matrixEntropy_eq_sum {n : Type*} [Fintype n] [DecidableEq n] (N : Matrix n n ℂ)
    (hN : N.IsHermitian) : matrixEntropy N = ∑ i, Real.negMulLog (hN.eigenvalues i) := by
  unfold matrixEntropy
  rw [dif_pos hN]

theorem sum_eigenvalues_eq_roots {k : Type*} {fk : Fintype k} {ik : DecidableEq k}
    {C : Matrix k k ℂ} (hC : C.IsHermitian) (f : ℝ → ℝ) :
    ∑ i, f (hC.eigenvalues i) = ((C.charpoly.roots.map RCLike.re).map f).sum := by
  rw [hC.roots_charpoly_eq_eigenvalues]
  simp only [Multiset.map_map, Function.comp_def, RCLike.ofReal_re]
  rfl

theorem matrixEntropy_submatrix {m n : Type*} {fm : Fintype m} {fn : Fintype n}
    {im : DecidableEq m} {inn : DecidableEq n} (A : Matrix n n ℂ) (e : m ≃ n) :
    @matrixEntropy m fm im (A.submatrix e e) = @matrixEntropy n fn inn A := by
  unfold matrixEntropy
  by_cases hA : A.IsHermitian
  · have hB : (A.submatrix e e).IsHermitian := hA.submatrix e
    rw [dif_pos hB, dif_pos hA, sum_eigenvalues_eq_roots hB, sum_eigenvalues_eq_roots hA]
    have := Matrix.charpoly_reindex e.symm A
    simp only [Matrix.reindex_apply, Equiv.symm_symm] at this
    rw [this]
  · have hB : ¬ (A.submatrix e e).IsHermitian := by rwa [Matrix.isHermitian_submatrix_equiv]
    rw [dif_neg hB, dif_neg hA]

theorem glue_assoc (A B C : Finset ℤ)
    (h1 : A ∪ B ⊆ A ∪ (B ∪ C)) (h2 : C ⊆ A ∪ (B ∪ C)) (hd1 : Disjoint (A ∪ B) C)
    (hc1 : ∀ x ∈ A ∪ (B ∪ C), x ∈ A ∪ B ∨ x ∈ C)
    (h3 : A ⊆ A ∪ B) (h4 : B ⊆ A ∪ B) (hd2 : Disjoint A B) (hc2 : ∀ x ∈ A ∪ B, x ∈ A ∨ x ∈ B)
    (h5 : A ⊆ A ∪ (B ∪ C)) (h6 : B ∪ C ⊆ A ∪ (B ∪ C)) (hd3 : Disjoint A (B ∪ C))
    (hc3 : ∀ x ∈ A ∪ (B ∪ C), x ∈ A ∨ x ∈ B ∪ C)
    (h7 : B ⊆ B ∪ C) (h8 : C ⊆ B ∪ C) (hd4 : Disjoint B C) (hc4 : ∀ x ∈ B ∪ C, x ∈ B ∨ x ∈ C)
    (a : A → Fin d) (y : B → Fin d) (z : C → Fin d) :
    (glueEquiv (A ∪ B) C (A ∪ (B ∪ C)) h1 h2 hd1 hc1).symm
        ((glueEquiv A B (A ∪ B) h3 h4 hd2 hc2).symm (a, y), z) =
      (glueEquiv A (B ∪ C) (A ∪ (B ∪ C)) h5 h6 hd3 hc3).symm
        (a, (glueEquiv B C (B ∪ C) h7 h8 hd4 hc4).symm (y, z)) := by
  funext s
  simp only [glueEquiv_symm_apply]
  by_cases hA : s.1 ∈ A
  · have hAB : s.1 ∈ A ∪ B := Finset.mem_union_left _ hA
    rw [dif_pos hAB, dif_pos hA, dif_pos hA]
  · by_cases hB : s.1 ∈ B
    · have hAB : s.1 ∈ A ∪ B := Finset.mem_union_right _ hB
      rw [dif_pos hAB, dif_neg hA, dif_neg hA, dif_pos hB]
    · have hAB : s.1 ∉ A ∪ B := by
        rw [Finset.mem_union]; tauto
      rw [dif_neg hAB, dif_neg hA, dif_neg hB]

end SSA

section SSAMain

open HaagEntropic QuantumState

variable {d : ℕ}

theorem localEntropy_eq_sum_sub (ω : QLState ℤ d) (X : Finset ℤ) {m : Type} [Fintype m]
    [DecidableEq m] (e : m ≃ (X → Fin d)) (h : ((densityMatrix ω X).submatrix e e).IsHermitian) :
    localEntropy ω X = ∑ k, Real.negMulLog (h.eigenvalues k) := by
  unfold localEntropy
  exact (matrixEntropy_submatrix (densityMatrix ω X) e).symm.trans (matrixEntropy_eq_sum _ h)


theorem localEntropy_ssa (ω : QLState ℤ d) (hd : 0 < d) (A B C : Finset ℤ)
    (hAB : Disjoint A B) (hAC : Disjoint A C) (hBC : Disjoint B C) :
    localEntropy ω (A ∪ (B ∪ C)) + localEntropy ω B ≤
      localEntropy ω (A ∪ B) + localEntropy ω (B ∪ C) := by
  have hne : ∀ X : Finset ℤ, Nonempty (X → Fin d) := fun X => ⟨fun _ => ⟨0, hd⟩⟩
  haveI := hne A
  haveI := hne B
  haveI := hne C
  have hA_BC : Disjoint A (B ∪ C) := Finset.disjoint_union_right.mpr ⟨hAB, hAC⟩
  have hAB_C : Disjoint (A ∪ B) C := Finset.disjoint_union_left.mpr ⟨hAC, hBC⟩
  have s1 : A ∪ B ⊆ A ∪ (B ∪ C) := by
    intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  have s2 : C ⊆ A ∪ (B ∪ C) := by
    intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  have c1 : ∀ x ∈ A ∪ (B ∪ C), x ∈ A ∪ B ∨ x ∈ C := by
    intro x hx; simp only [Finset.mem_union] at hx ⊢; tauto
  let eBC := glueEquiv (d := d) B C (B ∪ C) Finset.subset_union_left Finset.subset_union_right hBC
    (fun x hx => Finset.mem_union.mp hx)
  let eAB := glueEquiv (d := d) A B (A ∪ B) Finset.subset_union_left Finset.subset_union_right hAB
    (fun x hx => Finset.mem_union.mp hx)
  let eA_BC := glueEquiv (d := d) A (B ∪ C) (A ∪ (B ∪ C)) Finset.subset_union_left
    Finset.subset_union_right hA_BC (fun x hx => Finset.mem_union.mp hx)
  let eAB_C := glueEquiv (d := d) (A ∪ B) C (A ∪ (B ∪ C)) s1 s2 hAB_C c1
  let E : (A → Fin d) × ((B → Fin d) × (C → Fin d)) ≃ ((A ∪ (B ∪ C) : Finset ℤ) → Fin d) :=
    (Equiv.prodCongr (Equiv.refl _) eBC.symm).trans eA_BC.symm
  let bA : @OrthonormalBasis (A → Fin d) ℂ _ (EuclideanSpace ℂ (A → Fin d))
      Qudit.toNormedAddCommGroup Qudit.toInnerProductSpace _ := EuclideanSpace.basisFun _ ℂ
  let bB : @OrthonormalBasis (B → Fin d) ℂ _ (EuclideanSpace ℂ (B → Fin d))
      Qudit.toNormedAddCommGroup Qudit.toInnerProductSpace _ := EuclideanSpace.basisFun _ ℂ
  let bC : @OrthonormalBasis (C → Fin d) ℂ _ (EuclideanSpace ℂ (C → Fin d))
      Qudit.toNormedAddCommGroup Qudit.toInnerProductSpace _ := EuclideanSpace.basisFun _ ℂ
  let bBC : @OrthonormalBasis ((B → Fin d) × (C → Fin d)) ℂ _
      (EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d))
      Qudit.toNormedAddCommGroup Qudit.toInnerProductSpace _ := bB.tensorProduct bC
  let bAB : @OrthonormalBasis ((A → Fin d) × (B → Fin d)) ℂ _
      (EuclideanSpace ℂ (A → Fin d) ⊗[ℂ] EuclideanSpace ℂ (B → Fin d))
      Qudit.toNormedAddCommGroup Qudit.toInnerProductSpace _ := bA.tensorProduct bB
  let b : @OrthonormalBasis ((A → Fin d) × ((B → Fin d) × (C → Fin d))) ℂ _
      (EuclideanSpace ℂ (A → Fin d) ⊗[ℂ]
        (EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d)))
      Qudit.toNormedAddCommGroup Qudit.toInnerProductSpace _ := bA.tensorProduct bBC
  haveI : Nontrivial (EuclideanSpace ℂ (A → Fin d)) := nontrivial_of_onb bA
  haveI : Nontrivial (EuclideanSpace ℂ (B → Fin d)) := nontrivial_of_onb bB
  haveI : Nontrivial (EuclideanSpace ℂ (C → Fin d)) := nontrivial_of_onb bC
  let N := (densityMatrix ω (A ∪ (B ∪ C))).submatrix E E
  have hNpsd : N.PosSemidef := (dm_posSemidef ω _ (hne _)).submatrix E
  let ρ := opOf b N
  have hρ : 0 ≤ ρ := (LinearMap.nonneg_iff_isPositive _).mpr (opOf_isPositive _ _ hNpsd)
  have hTr : Tr (ℋ := EuclideanSpace ℂ (A → Fin d) ⊗[ℂ]
      (EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d))) ρ = 1 := by
    show LinearMap.trace ℂ _ (opOf b N) = 1
    rw [trace_opOf]
    rw [← dm_trace ω (A ∪ (B ∪ C))]
    simp only [Matrix.trace, Matrix.diag, N, Matrix.submatrix_apply]
    exact Equiv.sum_comp E (fun y => densityMatrix ω (A ∪ (B ∪ C)) y y)
  have hssa := VonNeumann.strongSubadditivity_of_state (ℋA := EuclideanSpace ℂ (A → Fin d))
    (ℋB := EuclideanSpace ℂ (B → Fin d)) (ℋC := EuclideanSpace ℂ (C → Fin d)) ρ hρ hTr
  -- the four reduced matrices
  have hcBC : ∀ x ∈ B ∪ C, x ∈ B ∨ x ∈ C := fun x hx => Finset.mem_union.mp hx
  have hcAB : ∀ x ∈ A ∪ B, x ∈ A ∨ x ∈ B := fun x hx => Finset.mem_union.mp hx
  have hcA_BC : ∀ x ∈ A ∪ (B ∪ C), x ∈ A ∨ x ∈ B ∪ C := fun x hx => Finset.mem_union.mp hx
  have hMBC : (fun j j' => ∑ i, N (i, j) (i, j')) =
      (densityMatrix ω (B ∪ C)).submatrix eBC.symm eBC.symm := by
    funext p p'
    rw [Matrix.submatrix_apply, dm_marg_right ω A (B ∪ C) (A ∪ (B ∪ C)) Finset.subset_union_left
      Finset.subset_union_right hA_BC hcA_BC (eBC.symm p) (eBC.symm p')]
    rfl
  have hMB : (fun y y' => ∑ z, ((densityMatrix ω (B ∪ C)).submatrix eBC.symm eBC.symm) (y, z) (y', z))
      = (densityMatrix ω B).submatrix (Equiv.refl _) (Equiv.refl _) := by
    funext y y'
    rw [Matrix.submatrix_apply, dm_marg_left ω B C (B ∪ C) Finset.subset_union_left
      Finset.subset_union_right hBC hcBC]
    rfl
  have hMAB : (fun p p' => ∑ k, N (p.1, (p.2, k)) (p'.1, (p'.2, k))) =
      (densityMatrix ω (A ∪ B)).submatrix eAB.symm eAB.symm := by
    funext p p'
    rw [Matrix.submatrix_apply, dm_marg_left ω (A ∪ B) C (A ∪ (B ∪ C)) s1 s2 hAB_C c1]
    refine Finset.sum_congr rfl (fun z _ => ?_)
    simp only [N, Matrix.submatrix_apply, E, Equiv.trans_apply, Equiv.prodCongr_apply,
      Equiv.coe_refl, id, Prod.map]
    rw [glue_assoc A B C s1 s2 hAB_C c1 Finset.subset_union_left Finset.subset_union_right hAB hcAB
      Finset.subset_union_left Finset.subset_union_right hA_BC hcA_BC Finset.subset_union_left
      Finset.subset_union_right hBC hcBC, glue_assoc A B C s1 s2 hAB_C c1 Finset.subset_union_left
      Finset.subset_union_right hAB hcAB Finset.subset_union_left Finset.subset_union_right hA_BC
      hcA_BC Finset.subset_union_left Finset.subset_union_right hBC hcBC]
  have hNh : N.IsHermitian := hNpsd.1
  have hBCh : ((densityMatrix ω (B ∪ C)).submatrix eBC.symm eBC.symm).IsHermitian :=
    (dm_isHermitian ω _).submatrix _
  have hBh : ((densityMatrix ω B).submatrix (Equiv.refl (B → Fin d)) (Equiv.refl _)).IsHermitian :=
    (dm_isHermitian ω _).submatrix _
  have hABh : ((densityMatrix ω (A ∪ B)).submatrix eAB.symm eAB.symm).IsHermitian :=
    (dm_isHermitian ω _).submatrix _
  haveI : Nontrivial (EuclideanSpace ℂ (A → Fin d) ⊗[ℂ]
      (EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d))) := nontrivial_of_onb b
  haveI : Nontrivial (EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d)) :=
    nontrivial_of_onb bBC
  haveI : Nontrivial (EuclideanSpace ℂ (A → Fin d) ⊗[ℂ] EuclideanSpace ℂ (B → Fin d)) :=
    nontrivial_of_onb bAB
  have E1 : VonNeumann.vonNeumannEntropy (ℋ := EuclideanSpace ℂ (A → Fin d) ⊗[ℂ]
      (EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d))) ρ =
      localEntropy ω (A ∪ (B ∪ C)) := by
    rw [localEntropy_eq_sum_sub ω _ E hNh]
    exact vnE_opOf (ℋ := EuclideanSpace ℂ (A → Fin d) ⊗[ℂ]
      (EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d)))
      b N hNh
  have hL := traceOutLeft_opOf (ℋ₁ := EuclideanSpace ℂ (A → Fin d))
    (ℋ₂ := EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d)) bA bBC N
  rw [hMBC] at hL
  have hL' : QuantumChannel.traceOutLeft (ℋ₁ := EuclideanSpace ℂ (A → Fin d))
      (ℋ₂ := EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d)) ρ =
      opOf bBC ((densityMatrix ω (B ∪ C)).submatrix eBC.symm eBC.symm) := hL
  have E4 : VonNeumann.vonNeumannEntropy
      (ℋ := EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d))
      (QuantumChannel.traceOutLeft (ℋ₁ := EuclideanSpace ℂ (A → Fin d))
        (ℋ₂ := EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d)) ρ) =
      localEntropy ω (B ∪ C) := by
    rw [hL', localEntropy_eq_sum_sub ω (B ∪ C) eBC.symm hBCh]
    exact vnE_opOf (ℋ := EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d))
      bBC _ hBCh
  have hR := traceOutRight_opOf (ℋ₁ := EuclideanSpace ℂ (B → Fin d))
    (ℋ₂ := EuclideanSpace ℂ (C → Fin d)) bB bC
    ((densityMatrix ω (B ∪ C)).submatrix eBC.symm eBC.symm)
  rw [hMB] at hR
  have E2 : VonNeumann.vonNeumannEntropy (ℋ := EuclideanSpace ℂ (B → Fin d))
      (QuantumChannel.traceOutRight (ℋ₂ := EuclideanSpace ℂ (B → Fin d))
        (ℋ₃ := EuclideanSpace ℂ (C → Fin d))
        (QuantumChannel.traceOutLeft (ℋ₁ := EuclideanSpace ℂ (A → Fin d))
          (ℋ₂ := EuclideanSpace ℂ (B → Fin d) ⊗[ℂ] EuclideanSpace ℂ (C → Fin d)) ρ)) =
      localEntropy ω B := by
    rw [hL']
    have hR' : QuantumChannel.traceOutRight (ℋ₂ := EuclideanSpace ℂ (B → Fin d))
        (ℋ₃ := EuclideanSpace ℂ (C → Fin d))
        (opOf bBC ((densityMatrix ω (B ∪ C)).submatrix eBC.symm eBC.symm)) =
        opOf bB ((densityMatrix ω B).submatrix (Equiv.refl _) (Equiv.refl _)) := hR
    rw [hR', localEntropy_eq_sum_sub ω B (Equiv.refl _) hBh]
    exact vnE_opOf (ℋ := EuclideanSpace ℂ (B → Fin d)) bB _ hBh
  have hT := traceOutThird_opOf (ℋ₁ := EuclideanSpace ℂ (A → Fin d))
    (ℋ₂ := EuclideanSpace ℂ (B → Fin d)) (ℋ₃ := EuclideanSpace ℂ (C → Fin d)) bA bB bC N
  rw [hMAB] at hT
  have hT' : QuantumChannel.traceOutThird (ℋ₁ := EuclideanSpace ℂ (A → Fin d))
      (ℋ₂ := EuclideanSpace ℂ (B → Fin d)) (ℋ₃ := EuclideanSpace ℂ (C → Fin d)) ρ =
      opOf bAB ((densityMatrix ω (A ∪ B)).submatrix eAB.symm eAB.symm) := hT
  have E3 : VonNeumann.vonNeumannEntropy
      (ℋ := EuclideanSpace ℂ (A → Fin d) ⊗[ℂ] EuclideanSpace ℂ (B → Fin d))
      (QuantumChannel.traceOutThird (ℋ₁ := EuclideanSpace ℂ (A → Fin d))
        (ℋ₂ := EuclideanSpace ℂ (B → Fin d)) (ℋ₃ := EuclideanSpace ℂ (C → Fin d)) ρ) =
      localEntropy ω (A ∪ B) := by
    rw [hT', localEntropy_eq_sum_sub ω (A ∪ B) eAB.symm hABh]
    exact vnE_opOf (ℋ := EuclideanSpace ℂ (A → Fin d) ⊗[ℂ] EuclideanSpace ℂ (B → Fin d))
      bAB _ hABh
  rw [← E1, ← E2, ← E3, ← E4]
  exact hssa

end SSAMain

section Chain

open HaagEntropic

variable {d : ℕ}

theorem mem_shiftSet_iff (j : ℤ) (S : Finset ℤ) (y : ℤ) : y ∈ shiftSet j S ↔ y - j ∈ S := by
  simp only [shiftSet, Finset.mem_map, Equiv.coe_toEmbedding, Equiv.coe_addRight]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨y - j, h, by ring⟩

theorem pullConfig_bijective (j : ℤ) (S : Finset ℤ) :
    Function.Bijective (pullConfig (d := d) j S) := by
  constructor
  · intro σ σ' h
    funext y
    obtain ⟨y, hy⟩ := y
    have hy' : y - j ∈ S := (mem_shiftSet_iff j S y).1 hy
    have := congrFun h ⟨y - j, hy'⟩
    simp only [pullConfig, Equiv.coe_toEmbedding, Equiv.coe_addRight] at this
    have e : (⟨y - j + j, Finset.mem_map_of_mem _ hy'⟩ : shiftSet j S) = ⟨y, hy⟩ :=
      Subtype.ext (sub_add_cancel y j)
    rwa [e] at this
  · intro ρ
    refine ⟨fun y => ρ ⟨y.1 - j, (mem_shiftSet_iff j S y.1).1 y.2⟩, ?_⟩
    funext x
    simp only [pullConfig, Equiv.coe_toEmbedding, Equiv.coe_addRight]
    congr 1
    ext
    simp

noncomputable def pullEquiv (j : ℤ) (S : Finset ℤ) : (shiftSet j S → Fin d) ≃ (S → Fin d) :=
  Equiv.ofBijective _ (pullConfig_bijective j S)

theorem pullEquiv_apply (j : ℤ) (S : Finset ℤ) (σ : shiftSet j S → Fin d) :
    pullEquiv j S σ = pullConfig j S σ := rfl

theorem densityMatrix_shift1 (ω : QLState ℤ d) (hti : IsTranslationInvariant ω)
    (S : Finset ℤ) :
    densityMatrix ω (shiftSet 1 S) =
      (densityMatrix ω S).submatrix (pullEquiv 1 S) (pullEquiv 1 S) := by
  ext σ τ
  simp only [Matrix.submatrix_apply, pullEquiv_apply, densityMatrix]
  rw [← hti S]
  congr 1
  ext σ' τ'
  have hinj := (pullConfig_bijective (d := d) 1 S).1
  simp only [shiftAlg, Matrix.single_apply, hinj.eq_iff]

theorem localEntropy_shift1 (ω : QLState ℤ d) (hti : IsTranslationInvariant ω)
    (S : Finset ℤ) : localEntropy ω (shiftSet 1 S) = localEntropy ω S := by
  unfold localEntropy
  rw [densityMatrix_shift1 ω hti S]
  exact matrixEntropy_submatrix _ _

theorem localEntropy_nonneg (ω : QLState ℤ d) (hd : 0 < d) (S : Finset ℤ) :
    0 ≤ localEntropy ω S := by
  have hne : Nonempty (S → Fin d) := ⟨fun _ => ⟨0, hd⟩⟩
  have hpsd : ((densityMatrix ω S).submatrix (Equiv.refl (S → Fin d)) (Equiv.refl _)).PosSemidef :=
    (dm_posSemidef ω S hne).submatrix _
  rw [localEntropy_eq_sum_sub ω S (Equiv.refl _) hpsd.1]
  have hev : ∀ i, 0 ≤ hpsd.1.eigenvalues i := hpsd.eigenvalues_nonneg
  have htr : ∑ i, hpsd.1.eigenvalues i = 1 := by
    have h1 := hpsd.1.trace_eq_sum_eigenvalues
    have h2 : ((densityMatrix ω S).submatrix (Equiv.refl (S → Fin d)) (Equiv.refl _)).trace = 1 :=
      dm_trace ω S
    rw [h2] at h1
    have h3 := congrArg Complex.re h1
    simp only [Complex.one_re, Complex.re_sum, Complex.ofReal_re] at h3
    exact h3.symm
  apply Finset.sum_nonneg
  intro i _
  apply Real.negMulLog_nonneg (hev i)
  calc hpsd.1.eigenvalues i ≤ ∑ j, hpsd.1.eigenvalues j :=
        Finset.single_le_sum (fun j _ => hev j) (Finset.mem_univ i)
    _ = 1 := htr

theorem chain_conc (ω : QLState ℤ d) (hd : 0 < d) (hti : IsTranslationInvariant ω) (n : ℕ) :
    chainEntropy ω (n + 2) + chainEntropy ω n ≤ 2 * chainEntropy ω (n + 1) := by
  have hAB : Disjoint ({(0 : ℤ)} : Finset ℤ) (Finset.Ico (1 : ℤ) ((n : ℤ) + 1)) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_singleton] at hx
    simp only [Finset.mem_Ico] at hx'
    omega
  have hAC : Disjoint ({(0 : ℤ)} : Finset ℤ) ({(n : ℤ) + 1} : Finset ℤ) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_singleton] at hx hx'
    omega
  have hBC : Disjoint (Finset.Ico (1 : ℤ) ((n : ℤ) + 1)) ({(n : ℤ) + 1} : Finset ℤ) := by
    rw [Finset.disjoint_left]; intro x hx hx'
    simp only [Finset.mem_singleton] at hx'
    simp only [Finset.mem_Ico] at hx
    omega
  have h := localEntropy_ssa ω hd _ _ _ hAB hAC hBC
  have e1 : ({(0 : ℤ)} : Finset ℤ) ∪ (Finset.Ico (1 : ℤ) ((n : ℤ) + 1) ∪ {(n : ℤ) + 1}) =
      Finset.Ico (0 : ℤ) ((n + 2 : ℕ) : ℤ) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    push_cast
    omega
  have e2 : ({(0 : ℤ)} : Finset ℤ) ∪ Finset.Ico (1 : ℤ) ((n : ℤ) + 1) =
      Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ) := by
    ext x
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    push_cast
    omega
  have e3 : Finset.Ico (1 : ℤ) ((n : ℤ) + 1) = shiftSet 1 (Finset.Ico (0 : ℤ) (n : ℤ)) := by
    ext x
    rw [mem_shiftSet_iff]
    simp only [Finset.mem_Ico]
    omega
  have e4 : Finset.Ico (1 : ℤ) ((n : ℤ) + 1) ∪ {(n : ℤ) + 1} =
      shiftSet 1 (Finset.Ico (0 : ℤ) ((n + 1 : ℕ) : ℤ)) := by
    ext x
    rw [mem_shiftSet_iff]
    simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_Ico]
    push_cast
    omega
  rw [e1, e2, e4, localEntropy_shift1 ω hti, e3, localEntropy_shift1 ω hti] at h
  unfold chainEntropy
  linarith

theorem no_state_d0 (ω : QLState ℤ 0) : False := by
  have h1 := ω.unital {0}
  have h0 : (1 : LocalAlg 0 ({0} : Finset ℤ)) = 0 := by
    ext σ τ
    exact (σ ⟨0, Finset.mem_singleton_self 0⟩).elim0
  rw [h0, map_zero] at h1
  exact zero_ne_one h1

end Chain

section Analysis

open Filter Topology


theorem seq_telescope (S : ℕ → ℝ) (a k : ℕ) :
    S (a + k) - S a = ∑ j ∈ Finset.range k, (S (a + j + 1) - S (a + j)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, ← ih]
    rw [show a + (k + 1) = a + k + 1 by omega]
    ring

theorem seq_analysis (S : ℕ → ℝ) (hnn : ∀ n, 0 ≤ S n)
    (hconc : ∀ n, S (n + 2) + S n ≤ 2 * S (n + 1)) :
    ∃ s : ℝ, Tendsto (fun n : ℕ => S n / n) atTop (𝓝 s) ∧
      ∀ m : ℕ, Tendsto (fun n : ℕ => S (n + m) - S (n - m)) atTop (𝓝 (2 * m * s)) := by
  set Δ : ℕ → ℝ := fun n => S (n + 1) - S n with hΔ
  have hanti : Antitone Δ := by
    apply antitone_nat_of_succ_le
    intro n
    have := hconc n
    simp only [hΔ]
    rw [show n + 1 + 1 = n + 2 by omega]
    linarith
  have hstep : ∀ N k : ℕ, S (N + k) ≤ S N + k * Δ N := by
    intro N k
    induction k with
    | zero => simp
    | succ k ih =>
      have h1 : Δ (N + k) ≤ Δ N := hanti (Nat.le_add_right N k)
      have h2 : S (N + (k + 1)) = S (N + k) + Δ (N + k) := by
        simp only [hΔ]
        rw [show N + (k + 1) = N + k + 1 by omega]
        ring
      rw [h2]
      push_cast
      nlinarith
  have hpos : ∀ n, 0 ≤ Δ n := by
    intro N
    by_contra hneg
    push Not at hneg
    obtain ⟨k, hk⟩ := exists_nat_gt (S N / (-Δ N))
    have hk' : S N < k * (-Δ N) := by
      rwa [div_lt_iff₀ (by linarith)] at hk
    have := hstep N k
    have := hnn (N + k)
    nlinarith
  have hbdd : BddBelow (Set.range Δ) := ⟨0, by rintro _ ⟨n, rfl⟩; exact hpos n⟩
  have hlim : Tendsto Δ atTop (𝓝 (⨅ n, Δ n)) := tendsto_atTop_ciInf hanti hbdd
  set s := ⨅ n, Δ n with hs
  refine ⟨s, ?_, ?_⟩
  · have hsum : ∀ n : ℕ, S n = S 0 + ∑ i ∈ Finset.range n, Δ i := by
      intro n
      have := seq_telescope S 0 n
      simp only [zero_add] at this
      simp only [hΔ]
      linarith
    have hc := hlim.cesaro
    have h0 : Tendsto (fun n : ℕ => S 0 / (n : ℝ)) atTop (𝓝 0) :=
      tendsto_const_div_atTop_nhds_zero_nat (S 0)
    have := h0.add hc
    rw [zero_add] at this
    refine this.congr (fun n => ?_)
    rw [hsum n, add_div, div_eq_inv_mul ( ∑ i ∈ Finset.range n, Δ i)]
  · intro m
    have hterm : ∀ j : ℕ, Tendsto (fun n : ℕ => Δ (n - m + j)) atTop (𝓝 s) := by
      intro j
      apply hlim.comp
      apply tendsto_atTop_atTop.mpr
      intro b
      refine ⟨b + m, fun n hn => ?_⟩
      omega
    have hfs := tendsto_finsetSum (Finset.range (2 * m)) (fun j _ => hterm j)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hfs
    push_cast at hfs
    refine hfs.congr' ?_
    filter_upwards [eventually_ge_atTop m] with n hn
    have := seq_telescope S (n - m) (2 * m)
    rw [show n - m + 2 * m = n + m by omega] at this
    rw [this]


end Analysis

end W63E20

open HaagEntropic Filter Topology

theorem solution {d : ℕ} (ω : QLState ℤ d) (hti : IsTranslationInvariant ω) :
    ∃ s : ℝ, Tendsto (fun n : ℕ => chainEntropy ω n / n) atTop (𝓝 s) ∧
      ∀ m : ℕ, Tendsto (fun n : ℕ => chainEntropy ω (n + m) - chainEntropy ω (n - m)) atTop
        (𝓝 (2 * m * s)) := by
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd
    exact (W63E20.no_state_d0 ω).elim
  · exact W63E20.seq_analysis (chainEntropy ω) (fun n => W63E20.localEntropy_nonneg ω hd _)
      (fun n => W63E20.chain_conc ω hd hti n)
