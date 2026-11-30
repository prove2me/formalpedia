-- Prove2me | Definitions.hex_ef.hex_34.Def_SYK_Probability_GaussianChaos_HermiteDensity
-- name    : SYK_Probability_GaussianChaos_HermiteDensity
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:08:42.887185+00:00
-- url     : https://prove2.me/theorems/ef34e8c2-9087-5f11-8e71-3e739c6d27e9
-- title:
--   Hermite Density
-- statement:
--   Definitions and structural lemmas for Hermite Density, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/Probability/GaussianChaos/HermiteDensity.lean

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Mathlib.Algebra.Polynomial.Sequence
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
namespace SYK.GaussianChaos
noncomputable def realHermiteSequence : Polynomial.Sequence ℝ where
  elems' n := (Polynomial.hermite n).map (Int.castRingHom ℝ)
  degree_eq' n := by
    rw [Polynomial.degree_map_eq_of_isUnit_leadingCoeff
      (Int.castRingHom ℝ) (by simp [Polynomial.hermite_monic n])]
    exact Polynomial.degree_hermite n
noncomputable def realHermiteBasis : Module.Basis ℕ ℝ (Polynomial ℝ) :=
  realHermiteSequence.basis (by
    intro n
    simp [realHermiteSequence, (Polynomial.hermite_monic n).map])
theorem realHermiteBasis_apply (n : ℕ) :
    realHermiteBasis n = (Polynomial.hermite n).map (Int.castRingHom ℝ) := by
  simp [realHermiteBasis, realHermiteSequence]
def polynomialProdEval {ι : Type*} [Fintype ι]
    (p : ι → Polynomial ℝ) : (ι → ℝ) → ℝ :=
  fun g => ∏ i, (p i).eval (g i)
theorem polynomialProdEval_update {ι : Type*} [Fintype ι] [DecidableEq ι]
    (p : ι → Polynomial ℝ) (i : ι) (q : Polynomial ℝ) :
    polynomialProdEval (Function.update p i q) =
      fun g => q.eval (g i) * ∏ j ∈ Finset.univ.erase i, (p j).eval (g j) := by
  funext g
  have hfun : (fun j => ((Function.update p i q) j).eval (g j)) =
      Function.update (fun j => (p j).eval (g j)) i (q.eval (g i)) := by
    funext j
    by_cases hji : j = i
    · subst j; simp
    · simp [hji]
  simp only [polynomialProdEval, hfun]
  rw [Finset.prod_update_of_mem (Finset.mem_univ i)]
  simp only [Finset.sdiff_singleton_eq_erase]
noncomputable def polynomialProdEvalCoordLinear {ι : Type*} [Fintype ι]
    [DecidableEq ι] (p : ι → Polynomial ℝ) (i : ι) :
    Polynomial ℝ →ₗ[ℝ] ((ι → ℝ) → ℝ) where
  toFun q := polynomialProdEval (Function.update p i q)
  map_add' q₁ q₂ := by
    funext g
    simp [polynomialProdEval_update, Polynomial.eval_add, add_mul]
  map_smul' a q := by
    funext g
    simp [polynomialProdEval_update, Polynomial.eval_smul, smul_eq_mul, mul_assoc]
theorem polynomialProdEval_hermite {ι : Type*} [Fintype ι]
    (α : ι → ℕ) :
    polynomialProdEval (fun i => realHermiteBasis (α i)) = hermiteMulti α := by
  funext g
  simp [polynomialProdEval, realHermiteBasis_apply, hermiteMulti,
    Polynomial.eval_map, Polynomial.aeval_def]
theorem polynomialProdEval_mem_hermiteMulti_span {ι : Type*} [Fintype ι]
    (p : ι → Polynomial ℝ) :
    polynomialProdEval p ∈
      Submodule.span ℝ (Set.range (fun α : ι → ℕ => hermiteMulti α)) := by
  classical
  let M : Submodule ℝ ((ι → ℝ) → ℝ) :=
    Submodule.span ℝ (Set.range (fun α : ι → ℕ => hermiteMulti α))
  have hP : ∀ s : Finset ι, ∀ p : ι → Polynomial ℝ,
      (∀ j, j ∉ s → ∃ n, p j = realHermiteBasis n) →
      polynomialProdEval p ∈ M := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
        intro p hp
        choose α hα using (fun j => hp j (by simp))
        have hpeq : p = fun j => realHermiteBasis (α j) := funext hα
        rw [hpeq, polynomialProdEval_hermite]
        exact Submodule.subset_span ⟨α, rfl⟩
    | @insert i s his ih =>
        intro p hp
        have hspan : p i ∈ Submodule.span ℝ (Set.range realHermiteBasis) := by
          rw [realHermiteBasis.span_eq]
          trivial
        have hmap : ∀ q ∈ Submodule.span ℝ (Set.range realHermiteBasis),
            polynomialProdEvalCoordLinear p i q ∈ M := by
          intro q hq
          induction hq using Submodule.span_induction with
          | mem q hq =>
              obtain ⟨n, rfl⟩ := hq
              change polynomialProdEval (Function.update p i (realHermiteBasis n)) ∈ M
              apply ih
              intro j hjs
              by_cases hji : j = i
              · subst j
                exact ⟨n, by simp⟩
              · obtain ⟨m, hm⟩ := hp j (by simp [hji, hjs])
                exact ⟨m, by simpa [hji] using hm⟩
          | zero => simp
          | add q r _ _ hq hr => simpa using M.add_mem hq hr
          | smul a q _ hq => simpa using M.smul_mem a hq
        have hi := hmap (p i) hspan
        simpa [polynomialProdEvalCoordLinear] using hi
  exact hP Finset.univ p (by simp)
theorem mvPolynomial_eval_mem_hermiteMulti_span {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) :
    (fun g : ι → ℝ => MvPolynomial.aeval g p) ∈
      Submodule.span ℝ (Set.range (fun α : ι → ℕ => hermiteMulti α)) := by
  classical
  induction p using MvPolynomial.induction_on' with
  | add p q hp hq =>
      convert Submodule.add_mem _ hp hq using 1
      funext g
      simp
  | monomial s a =>
      have hq := polynomialProdEval_mem_hermiteMulti_span
        (fun i : ι => Polynomial.X ^ s i)
      have heq : (fun g : ι → ℝ => MvPolynomial.aeval g (MvPolynomial.monomial s a)) =
          a • polynomialProdEval (fun i : ι => Polynomial.X ^ s i) := by
        funext g
        have hprod : s.prod (fun i k => g i ^ k) = ∏ i, g i ^ s i := by
          simp only [Finsupp.prod]
          apply Finset.prod_subset (Finset.subset_univ _)
          intro i _ hi
          simp [Finsupp.notMem_support_iff.mp hi]
        simp [MvPolynomial.aeval_monomial, polynomialProdEval, hprod, smul_eq_mul]
      rw [heq]
      exact Submodule.smul_mem _ a hq
theorem memLp_and_span_of_mem_hermiteMulti_span {ι : Type*} [Fintype ι]
    {f : (ι → ℝ) → ℝ}
    (hf : f ∈ Submodule.span ℝ
      (Set.range (fun α : ι → ℕ => hermiteMulti α))) :
    ∃ h : MeasureTheory.MemLp f 2 (gaussianCouplings ι),
      h.toLp f ∈ Submodule.span ℝ (Set.range (hermiteLp (ι := ι))) := by
  let M : Submodule ℝ (MeasureTheory.Lp ℝ 2 (gaussianCouplings ι)) :=
    Submodule.span ℝ (Set.range (hermiteLp (ι := ι)))
  induction hf using Submodule.span_induction with
  | mem f hf =>
      obtain ⟨α, rfl⟩ := hf
      exact ⟨hermiteMulti_memLp_two α, Submodule.subset_span ⟨α, rfl⟩⟩
  | zero =>
      refine ⟨MeasureTheory.MemLp.zero, ?_⟩
      simp
  | add f g _ _ hf hg =>
      obtain ⟨hf, hfm⟩ := hf
      obtain ⟨hg, hgm⟩ := hg
      refine ⟨hf.add hg, ?_⟩
      rw [MeasureTheory.MemLp.toLp_add hf hg]
      exact M.add_mem hfm hgm
  | smul a f _ hf =>
      obtain ⟨hf, hfm⟩ := hf
      refine ⟨hf.const_smul a, ?_⟩
      rw [MeasureTheory.MemLp.toLp_const_smul a hf]
      exact M.smul_mem a hfm
theorem mvPolynomial_eval_memLp_and_hermiteSpan {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) :
    ∃ h : MeasureTheory.MemLp (fun g : ι → ℝ => MvPolynomial.aeval g p) 2
        (gaussianCouplings ι),
      h.toLp (fun g : ι → ℝ => MvPolynomial.aeval g p) ∈
        Submodule.span ℝ (Set.range (hermiteLp (ι := ι))) :=
  memLp_and_span_of_mem_hermiteMulti_span
    (mvPolynomial_eval_mem_hermiteMulti_span p)
@[expose] noncomputable def mvPolynomialLp {ι : Type*} [Fintype ι]
    (p : MvPolynomial ι ℝ) : MeasureTheory.Lp ℝ 2 (gaussianCouplings ι) :=
  (mvPolynomial_eval_memLp_and_hermiteSpan p).choose.toLp
    (fun g : ι → ℝ => MvPolynomial.aeval g p)
end SYK.GaussianChaos


