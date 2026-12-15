-- Prove2me | solution 1 for AccessibleMaps.omega_isDensity
-- status  : ACCEPTED   (prove)
-- author  : @mrfancypants
-- created : 2026-12-15T04:40:36.818448+00:00
-- url     : https://prove2.me/submissions/6569cc59-7c76-42ca-997c-007bd6b4b03e

import Mathlib
import Definitions.hex_ee.hex_20.Def_HayashiHoeffding_IsDensityOp
import Definitions.hex_27.hex_c0.Def_AccessibleMaps_trA

open HayashiHoeffding
open QAlgorithms.Papers.Independent.Next46.P02
open scoped ENNReal ComplexConjugate InnerProductSpace

namespace AccessibleMaps

variable {a H : Type*} [Fintype a] [DecidableEq a] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H]

section Helpers
variable {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]

theorem parseval_real {ι : Type*} (b : HilbertBasis ι ℂ K) (x : K) :
    HasSum (fun i => ‖⟪b i, x⟫_ℂ‖ ^ 2) (‖x‖ ^ 2) := by
  have h := (b.hasSum_inner_mul_inner x x)
  have h2 := (Complex.reCLM.hasSum h)
  convert h2 using 1
  · ext i
    have : ⟪x, b i⟫_ℂ * ⟪b i, x⟫_ℂ = ((‖⟪b i, x⟫_ℂ‖ ^ 2 : ℝ) : ℂ) := by
      rw [← inner_conj_symm x (b i), mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
    simp only [Complex.reCLM_apply]
    rw [this, Complex.ofReal_re]
  · simp only [Complex.reCLM_apply]
    rw [inner_self_eq_norm_sq_to_K]
    norm_cast

theorem parseval_ennreal {ι : Type*} (b : HilbertBasis ι ℂ K) (x : K) :
    ENNReal.ofReal (‖x‖ ^ 2) = ∑' i, ENNReal.ofReal (‖⟪b i, x⟫_ℂ‖ ^ 2) := by
  rw [← (parseval_real b x).tsum_eq]
  exact ENNReal.ofReal_tsum_of_nonneg (fun i => by positivity) (parseval_real b x).summable

theorem trace_indep {ι κ : Type*} (S : K →L[ℂ] K) (hS : IsSelfAdjoint S)
    (b : HilbertBasis ι ℂ K) (c : HilbertBasis κ ℂ K) :
    ∑' i, ENNReal.ofReal (‖S (b i)‖ ^ 2) = ∑' j, ENNReal.ofReal (‖S (c j)‖ ^ 2) := by
  have key : ∀ (i : ι) (j : κ), ‖⟪c j, S (b i)⟫_ℂ‖ = ‖⟪b i, S (c j)⟫_ℂ‖ := by
    intro i j
    have : ⟪c j, S (b i)⟫_ℂ = ⟪S (c j), b i⟫_ℂ := by
      rw [← ContinuousLinearMap.adjoint_inner_right, hS.adjoint_eq]
    rw [this, norm_inner_symm]
  calc ∑' i, ENNReal.ofReal (‖S (b i)‖ ^ 2)
      = ∑' i, ∑' j, ENNReal.ofReal (‖⟪c j, S (b i)⟫_ℂ‖ ^ 2) := by
        congr 1; ext i; exact parseval_ennreal c _
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖⟪c j, S (b i)⟫_ℂ‖ ^ 2) := ENNReal.tsum_comm
    _ = ∑' j, ∑' i, ENNReal.ofReal (‖⟪b i, S (c j)⟫_ℂ‖ ^ 2) := by
        congr 1; ext j; congr 1; ext i; rw [key]
    _ = ∑' j, ENNReal.ofReal (‖S (c j)‖ ^ 2) := by
        congr 1; ext j; exact (parseval_ennreal b _).symm
theorem modulus_of_nonneg (T : K →L[ℂ] K) (hT : 0 ≤ T) : hilbertOperatorModulus T = T := by
  have hsa : IsSelfAdjoint T := hT.isSelfAdjoint
  have hTT : (ContinuousLinearMap.adjoint T).comp T = T * T := by
    have := hsa.adjoint_eq
    rw [show ContinuousLinearMap.adjoint T = T from this]; rfl
  unfold hilbertOperatorModulus hilbertPositiveSqrt
  rw [hTT]
  have hT2 : (0 : K →L[ℂ] K) ≤ T * T := by
    have := star_mul_self_nonneg T
    rwa [hsa.star_eq] at this
  have hex : ∃ B : K →L[ℂ] K, B.IsPositive ∧ B.comp B = T * T :=
    ⟨T, (ContinuousLinearMap.nonneg_iff_isPositive T).1 hT, rfl⟩
  rw [dif_pos hex]
  split_ifs with h0
  · have := CFC.sqrt_mul_self T hT
    rw [h0] at this
    simpa using this
  · have hB := (Classical.choose_spec hex)
    have hBn : 0 ≤ Classical.choose hex := (ContinuousLinearMap.nonneg_iff_isPositive _).2 hB.1
    have : Classical.choose hex * Classical.choose hex = T * T := hB.2
    exact (CFC.mul_self_eq_mul_self_iff _ _ hBn hT).1 this
end Helpers

theorem inject_apply (j : a) (y : H) (i : a) : (inject j y) i = if i = j then y else 0 := by
  simp [inject, Pi.single_apply]

theorem inner_inject (j : a) (y : H) (x : Composite a H) :
    inner ℂ (inject j y) x = inner ℂ y (x j) := by
  rw [PiLp.inner_apply, Finset.sum_eq_single j]
  · simp [inject_apply]
  · intro i _ hij; simp [inject_apply, hij]
  · simp

theorem adjoint_inject (j : a) :
    ContinuousLinearMap.adjoint (inject j : H →L[ℂ] Composite a H) = PiLp.proj 2 (fun _ : a => H) j := by
  ext1 x
  apply ext_inner_left ℂ
  intro y
  rw [ContinuousLinearMap.adjoint_inner_right, inner_inject]
  rfl

theorem block_eq (T : Composite a H →L[ℂ] Composite a H) (i : a) :
    block T i i = ContinuousLinearMap.adjoint (inject i : H →L[ℂ] Composite a H) ∘L T ∘L inject i := by
  rw [adjoint_inject]; rfl

theorem inner_block (T : Composite a H →L[ℂ] Composite a H) (i : a) (x : H) :
    inner ℂ x (block T i i x) = inner ℂ (inject i x) (T (inject i x)) := by
  rw [block_eq]
  simp [← ContinuousLinearMap.adjoint_inner_right]

theorem trA_nonneg (τ : Composite a H →L[ℂ] Composite a H) (h : 0 ≤ τ) : 0 ≤ trA τ := by
  unfold trA
  apply Finset.sum_nonneg
  intro i _
  rw [block_eq]
  rw [ContinuousLinearMap.nonneg_iff_isPositive] at h ⊢
  exact h.adjoint_conj _


theorem diag_eq {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [CompleteSpace K]
    (τ : K →L[ℂ] K) (hτ : 0 ≤ τ) (x : K) :
    inner ℂ x (τ x) = ((‖(CFC.sqrt τ) x‖ ^ 2 : ℝ) : ℂ) := by
  have hS : 0 ≤ CFC.sqrt τ := CFC.sqrt_nonneg τ
  have hsa : IsSelfAdjoint (CFC.sqrt τ) := hS.isSelfAdjoint
  have h2 : CFC.sqrt τ * CFC.sqrt τ = τ := CFC.sqrt_mul_sqrt_self τ hτ
  conv_lhs => rw [← h2]
  have hsym := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.1 hsa
  have h3 : inner ℂ x ((CFC.sqrt τ) ((CFC.sqrt τ) x)) = inner ℂ ((CFC.sqrt τ) x) ((CFC.sqrt τ) x) :=
    (hsym x ((CFC.sqrt τ) x)).symm
  rw [ContinuousLinearMap.mul_apply, h3, inner_self_eq_norm_sq_to_K]
  norm_cast

theorem eq_of_inner_basis {ι : Type*} (e : HilbertBasis ι ℂ H) (y : H)
    (h : ∀ i, inner ℂ (e i) y = 0) : y = 0 := by
  have := e.hasSum_repr y
  have h0 : ∀ i, e.repr y i = 0 := fun i => by rw [e.repr_apply_apply]; exact h i
  simp only [h0, zero_smul] at this
  exact this.unique hasSum_zero

theorem omega_isDensity (τ : Composite a H →L[ℂ] Composite a H) (hτ : IsDensityOp τ) :
    IsDensityOp (trA τ) := by
  classical
  obtain ⟨h0, hsum, htr⟩ := hτ
  set K := Composite a H
  set S : K →L[ℂ] K := CFC.sqrt τ with hSdef
  have hSsa : IsSelfAdjoint S := (CFC.sqrt_nonneg τ).isSelfAdjoint
  have hmod := modulus_of_nonneg τ h0
  set b := referenceBasis (F := ℂ) (H := K) with hb
  -- the trace of τ as a real sum
  have hsum' : Summable (fun j : basisIndex ℂ K => ‖S (b j)‖ ^ 2) := by
    have := hsum
    unfold IsModulusTraceClass at this
    simp only [hmod, basisDiagonal] at this
    refine this.congr ?_
    intro j
    rw [diag_eq τ h0, RCLike.re_to_complex, Complex.ofReal_re]
  have htr' : ∑' j : basisIndex ℂ K, ‖S (b j)‖ ^ 2 = 1 := by
    unfold basisOperatorTrace at htr
    simp only [basisDiagonal] at htr
    have : ∀ j : basisIndex ℂ K, inner ℂ ((referenceBasis (F := ℂ) (H := K)) j)
        (τ ((referenceBasis (F := ℂ) (H := K)) j)) =
        ((‖S ((referenceBasis (F := ℂ) (H := K)) j)‖ ^ 2 : ℝ) : ℂ) :=
      fun j => diag_eq τ h0 _
    simp only [this] at htr
    rw [← Complex.ofReal_tsum] at htr
    exact_mod_cast htr
  -- product basis
  set e := referenceBasis (F := ℂ) (H := H) with he
  let u : a × basisIndex ℂ H → K := fun p => inject p.1 (e p.2)
  have huon : Orthonormal ℂ u := by
    rw [orthonormal_iff_ite]
    rintro ⟨k, i⟩ ⟨l, j⟩
    have hij := orthonormal_iff_ite.1 e.orthonormal i j
    simp only [u]
    rw [inner_inject, inject_apply]
    by_cases hkl : k = l
    · subst hkl
      simp [hij, Prod.ext_iff]
    · simp [hkl, Prod.ext_iff]
  have hbot : (Submodule.span ℂ (Set.range u))ᗮ = ⊥ := by
    rw [Submodule.eq_bot_iff]
    intro x hx
    rw [Submodule.mem_orthogonal] at hx
    ext k
    refine eq_of_inner_basis e _ (fun i => ?_)
    have := hx (u (k, i)) (Submodule.subset_span ⟨(k, i), rfl⟩)
    simp only [u] at this
    rw [inner_inject] at this
    simpa using this
  let c := HilbertBasis.mkOfOrthogonalEqBot huon hbot
  have hc : ⇑c = u := HilbertBasis.coe_mkOfOrthogonalEqBot huon hbot
  have hind := trace_indep S hSsa b c
  rw [hc] at hind
  have hE : ∑' p, ENNReal.ofReal (‖S (u p)‖ ^ 2) = 1 := by
    rw [← hind, ← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsum', htr']
    simp
  have hfsum : Summable (fun p => ‖S (u p)‖ ^ 2) := by
    have := ENNReal.summable_toReal (f := fun p => ENNReal.ofReal (‖S (u p)‖ ^ 2))
      (by rw [hE]; exact ENNReal.one_ne_top)
    refine this.congr (fun p => ?_)
    exact ENNReal.toReal_ofReal (by positivity)
  have htot : ∑' p, ‖S (u p)‖ ^ 2 = 1 := by
    have := ENNReal.ofReal_tsum_of_nonneg (fun p => (by positivity : 0 ≤ ‖S (u p)‖ ^ 2)) hfsum
    exact ENNReal.ofReal_eq_one.1 (this.trans hE)
  have hω0 : 0 ≤ trA τ := trA_nonneg τ h0
  have hdiag : ∀ i : basisIndex ℂ H, inner ℂ (e i) ((trA τ) (e i)) =
      ((∑ k, ‖S (u (k, i))‖ ^ 2 : ℝ) : ℂ) := by
    intro i
    unfold trA
    rw [ContinuousLinearMap.sum_apply, inner_sum]
    push_cast
    refine Finset.sum_congr rfl (fun k _ => ?_)
    rw [inner_block, diag_eq τ h0]
    push_cast
    rfl
  have h1 : HasSum (fun p => ‖S (u p)‖ ^ 2) 1 := by rw [← htot]; exact hfsum.hasSum
  have h2 : HasSum (fun q : basisIndex ℂ H × a => ‖S (u (q.2, q.1))‖ ^ 2) 1 :=
    ((Equiv.prodComm (basisIndex ℂ H) a).hasSum_iff (f := fun p => ‖S (u p)‖ ^ 2)).2 h1
  have h3 : HasSum (fun i : basisIndex ℂ H => ∑ k, ‖S (u (k, i))‖ ^ 2) 1 :=
    h2.prod_fiberwise (fun i => hasSum_fintype _)
  refine ⟨hω0, ?_, ?_⟩
  · unfold IsModulusTraceClass
    rw [modulus_of_nonneg _ hω0]
    refine h3.summable.congr (fun i => ?_)
    simp only [basisDiagonal]
    rw [RCLike.re_to_complex]
    have := hdiag i
    show _ = Complex.re (inner ℂ (e i) ((trA τ) (e i)))
    rw [this, Complex.ofReal_re]
  · unfold basisOperatorTrace
    have : ∀ i : basisIndex ℂ H, basisDiagonal (referenceBasis (F := ℂ) (H := H)) (trA τ) i =
        ((∑ k, ‖S (u (k, i))‖ ^ 2 : ℝ) : ℂ) := fun i => hdiag i
    simp only [this]
    rw [← Complex.ofReal_tsum, h3.tsum_eq]
    simp
end AccessibleMaps

open AccessibleMaps in
theorem solution {a H : Type*} [Fintype a] [DecidableEq a] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] [CompleteSpace H]
    (τ : Composite a H →L[ℂ] Composite a H) (hτ : IsDensityOp τ) :
    IsDensityOp (trA τ) :=
  omega_isDensity τ hτ
