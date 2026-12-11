-- Prove2me | solution 1 for MFInterchange.corollary_3_4
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T03:31:47.482477+00:00
-- url     : https://prove2.me/submissions/8584ed49-473d-4aad-be9a-31ed8b4211ca

import Definitions.hex_db.hex_94.Def_MFInterchange_FreeEnergy
import Theorems.hex_29.hex_dd.Thm_KWSpectrum_Estimator_eq_2_4_projections
import Theorems.hex_9d.hex_ce.Thm_MFInterchange_lemma_2_4
import Theorems.hex_c0.hex_05.Thm_MFInterchange_corollary_2_10
import Theorems.hex_ea.hex_3c.Thm_MFInterchange_lemma_C_2
import Theorems.hex_d1.hex_43.Thm_MFInterchange_theorem_3_5
open MFInterchange Matrix Finset
namespace InterchangePort
variable {n d : ℕ}
theorem tensorPow_mul (g h : Matrix (Fin d) (Fin d) ℂ) : tensorPow n g * tensorPow n h = tensorPow n (g*h) := by
  ext x y
  simp only [Matrix.mul_apply,tensorPow,Matrix.of_apply,← Finset.prod_mul_distrib,
    Finset.prod_univ_sum,Fintype.piFinset_univ]

theorem tensorPow_adjoint (g : Matrix (Fin d) (Fin d) ℂ) : (tensorPow n g)ᴴ = tensorPow n gᴴ := by
  ext x y
  simp [tensorPow, Matrix.conjTranspose_apply]

theorem tensorPow_one : tensorPow n (1 : Matrix (Fin d) (Fin d) ℂ) = 1 := by
  ext x y
  by_cases h : x = y
  · simp [h,tensorPow,Matrix.one_apply]
  · obtain ⟨i,hi⟩ : ∃ i, x i ≠ y i := by
      by_contra! hn
      exact h (funext hn)
    simp only [tensorPow,Matrix.of_apply,Matrix.one_apply,if_neg h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [hi]

theorem tensorPow_unitary (g : Matrix (Fin d) (Fin d) ℂ) (hg : g ∈ Matrix.unitaryGroup (Fin d) ℂ) :
    tensorPow n g ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change tensorPow n g * (tensorPow n g)ᴴ = 1
  rw [tensorPow_adjoint, tensorPow_mul, (show g * gᴴ = 1 from hg.2), tensorPow_one]

theorem perm_left (π : Equiv.Perm (Fin n)) (X : Op d n) (x y : Fin n → Fin d) :
    (P d π * X) x y = X (x ∘ π) y := by
  classical
  have key (w : Fin n → Fin d) : x = w ∘ π.symm ↔ w = x ∘ π := by
    constructor
    · rintro rfl; ext; simp
    · rintro rfl; ext; simp
  simp only [Matrix.mul_apply, P, QAlgorithms.Schur.tensorPermutation, Matrix.of_apply, key,
    ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ, if_true]

theorem perm_unitary (π : Equiv.Perm (Fin n)) : P d π ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ := by
  apply Matrix.mem_unitaryGroup_iff.mpr
  change P d π * (P d π)ᴴ = 1
  ext x y
  have h (z : Fin n → Fin d) : (z ∘ π) ∘ π.symm = z := by ext; simp
  rw [perm_left, Matrix.conjTranspose_apply]
  by_cases he : x = y <;> simp [P, QAlgorithms.Schur.tensorPermutation, h, Matrix.one_apply, he, eq_comm]

end InterchangePort


open MFInterchange Matrix Finset
open QAlgorithms QAlgorithms.Schur
namespace InterchangePort

/-- Trace of a physical isotypic projector in terms of both Schur–Weyl factors. -/
theorem isotypic_dimension {d n : ℕ} (lam : Omega d n) :
    (Pi lam).trace = (dimV lam : ℂ) * (dimW lam : ℂ) := by
  classical
  have hl : leftRegular (1 : Equiv.Perm (Fin n)) = 1 := by
    ext x y
    simp [leftRegular, Matrix.one_apply]
  have char : spechtCharacter lam 1 = (dimW lam : ℂ) := by
    rw [spechtCharacter, hl, Matrix.one_mul]
    let W := spechtSpace lam
    let B := EuclideanSpace.basisFun (Equiv.Perm (Fin n)) ℂ
    have proj : LinearMap.IsProj W W.starProjection.toLinearMap :=
      ⟨W.starProjection_apply_mem, fun x hx => W.starProjection_eq_self_iff.mpr hx⟩
    have ht := proj.trace
    rw [LinearMap.trace_eq_matrix_trace ℂ B.toBasis] at ht
    change (spechtProjection lam).trace = (Module.finrank ℂ W : ℂ)
    rw [← ht]
    apply congrArg Matrix.trace
    ext x y
    simp [spechtProjection, LinearMap.toMatrix_apply, B, W, QAlgorithms.ket,
      OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
      EuclideanSpace.inner_single_left, EuclideanSpace.basisFun_repr]
  have h := (KWSpectrum.Estimator.eq_2_4_projections lam).2.2.2.2.2.2.2 (1 : Equiv.Perm (Fin n))
  have h1 : tensorPermutation d n 1 = 1 := by ext x y; rfl
  simpa only [h1, Matrix.one_mul, char,Pi,dimV] using h

end InterchangePort


open MFInterchange Matrix Finset
open scoped ComplexOrder
namespace InterchangePort
private def rowShape (d n : ℕ) (hd : 2 ≤ d) : Omega d n := by
  let cells : Finset (ℕ × ℕ) := {0} ×ˢ range n
  let shape : YoungDiagram := ⟨cells, by
    intro b a hab hb
    change b ∈ ({0} : Finset ℕ) ×ˢ range n at hb
    change a ∈ ({0} : Finset ℕ) ×ˢ range n
    simp only [mem_product, mem_singleton, mem_range] at hb ⊢
    exact ⟨Nat.eq_zero_of_le_zero (hab.1.trans_eq hb.1), hab.2.trans_lt hb.2⟩⟩
  refine ⟨shape, ?_, ?_⟩
  · change cells.card = n
    simp [cells]
  · by_contra! h
    have hc := YoungDiagram.mem_iff_lt_colLen.mpr h
    change (d, 0) ∈ ({0} : Finset ℕ) ×ˢ range n at hc
    simp at hc
    omega

private theorem pi_mul_ite {d n : ℕ} (a b : Omega d n) :
    Pi a * Pi b = if a = b then Pi b else 0 := by
  classical
  have h := KWSpectrum.Estimator.eq_2_4_projections a
  by_cases e : a=b
  · subst b; rw [if_pos rfl]; exact h.2.2.1
  · rw [if_neg e]; exact h.2.2.2.1 b (Ne.symm e)

private theorem sum_pick {d n : ℕ} (s : Finset (Omega d n)) (f : Omega d n → ℂ) (b : Omega d n) :
    (∑ a ∈ s, f a • Pi a) * Pi b = if b ∈ s then f b • Pi b else 0 := by
  classical
  simp only [Finset.sum_mul, Matrix.smul_mul, pi_mul_ite, smul_ite, smul_zero, Finset.sum_ite_eq']

private theorem trace_pi_ne {d n : ℕ} (b : Omega d n) : (Pi b).trace ≠ 0 := by
  have hp := KWSpectrum.Estimator.eq_2_4_projections b
  intro hz
  apply hp.1
  apply Matrix.trace_conjTranspose_mul_self_eq_zero_iff.mp
  change ((Pi b)ᴴ * Pi b).trace = 0
  rw [show (Pi b)ᴴ = Pi b from hp.2.1, show Pi b * Pi b = Pi b from hp.2.2.1, hz]

private theorem local_in_span {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ) (lam : Omega d n) :
    Lloc G β n (Pi lam) ∈ Submodule.span ℂ (Set.range (Pi (d := d) (n := n))) := by
  rw [← lemma_2_4 d n hd hn]
  change ∀ Y ∈ _, Y * Lloc G β n (Pi lam) = Lloc G β n (Pi lam) * Y
  rintro _ ⟨⟨U,σ⟩,rfl⟩
  let C := Q n U * P d σ
  have hU : C ∈ Matrix.unitaryGroup (Fin n → Fin d) ℂ :=
    (Matrix.unitaryGroup _ _).mul_mem (tensorPow_unitary _ U.property.1) (perm_unitary σ)
  have hp := KWSpectrum.Estimator.eq_2_4_projections lam
  have hcomm : Commute (Pi lam) C := (hp.2.2.2.2.2.1 U.val).mul_right (hp.2.2.2.2.2.2.1 σ)
  have fixed : conjQP U σ (Pi lam) = Pi lam := by
    change C * Pi lam * Cᴴ = _
    rw [← hcomm.eq, Matrix.mul_assoc, (show C * Cᴴ = 1 from hU.2), Matrix.mul_one]
  have cov := corollary_2_10 d n hd hn G (DaviesMFHeis.metropolis β) U σ (Pi lam)
  rw [fixed] at cov
  change Lloc G β n (Pi lam) = C * Lloc G β n (Pi lam) * Cᴴ at cov
  have h := congrArg (· * C) cov
  rw [Matrix.mul_assoc (C * _) Cᴴ C, (show Cᴴ * C = 1 from hU.1), Matrix.mul_one] at h
  exact h.symm

private theorem local_expansion {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ)
    (μ : Omega d n) : Lloc G β n (Pi μ) = ∑ lam : Omega d n, chain G β n lam μ • Pi lam := by
  classical
  obtain ⟨f, hf⟩ := (Submodule.mem_span_range_iff_exists_fun ℂ).mp (local_in_span hd hn G β μ)
  have coeff (lam : Omega d n) : chain G β n lam μ = f lam := by
    change (Pi lam * Lloc G β n (Pi μ)).trace / (Pi lam).trace = _
    rw [Matrix.trace_mul_comm, ← hf, sum_pick, if_pos (Finset.mem_univ _), Matrix.trace_smul,
      smul_eq_mul, mul_div_cancel_right₀ _ (trace_pi_ne lam)]
  simpa only [coeff] using hf.symm

open scoped Matrix.Norms.Operator in
private theorem exp_eigen_projector {ι : Type*} [Fintype ι] [DecidableEq ι]
    (A P : Matrix ι ι ℂ) (c : ℂ) (h : A * P = c • P) :
    NormedSpace.exp A * P = Complex.exp c • P := by
  have hc : SemiconjBy P (algebraMap ℂ (Matrix ι ι ℂ) c) A := by
    rw [SemiconjBy, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul, Matrix.mul_one, h]
  have he := hc.exp_right.eq.symm
  rw [← NormedSpace.algebraMap_exp_comm, Algebra.algebraMap_eq_smul_one, Matrix.mul_smul,
    Matrix.mul_one, ← Complex.exp_eq_exp_ℂ] at he
  exact he

private theorem exp_sector {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (a : Omega d n) :
    NormedSpace.exp (-(β : ℂ) • Ham d n) * Pi a = (Real.exp (-β * energy a) : ℂ) • Pi a := by
  rw [Complex.ofReal_exp]
  apply exp_eigen_projector
  simp only [Matrix.smul_mul, lemma_C_2 d n hd hn a, smul_smul, Complex.ofReal_mul, Complex.ofReal_neg]

private theorem dim_pos {d n : ℕ} (a : Omega d n) : 0 < dimV a ∧ 0 < dimW a := by
  have h := trace_pi_ne a
  rw [isotypic_dimension] at h
  exact ⟨Nat.pos_of_ne_zero (fun e => (left_ne_zero_of_mul h) (by simp [e])),
    Nat.pos_of_ne_zero (fun e => (right_ne_zero_of_mul h) (by simp [e]))⟩

/-- The partition function as a sum over Young diagrams. -/
theorem partition_sum {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) :
    Zβ d n β = ∑ a : Omega d n, Real.exp (-β * energy a) * dimV a * dimW a := by
  classical
  have hs : ∑ a : Omega d n, Pi a = 1 :=
    (KWSpectrum.Estimator.eq_2_4_projections (rowShape d n hd)).2.2.2.2.1
  unfold Zβ
  conv_lhs => arg 1; arg 1; rw [← Matrix.mul_one (NormedSpace.exp _), ← hs, Finset.mul_sum]
  simp only [exp_sector hd hn, Matrix.trace_sum, Matrix.trace_smul, isotypic_dimension,
    smul_eq_mul, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.re_sum, Complex.ofReal_re, mul_assoc]

private theorem partition_pos {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) : 0 < Zβ d n β := by
  classical
  let : Nonempty (Omega d n) := ⟨rowShape d n hd⟩
  rw [partition_sum hd hn]
  apply Finset.sum_pos
  · intro a _
    obtain ⟨hv,hw⟩ := dim_pos a
    positivity
  · exact Finset.univ_nonempty

/-- Exact Gibbs probability of a Schur–Weyl sector, including both multiplicities. -/
theorem gibbs_weight {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (β : ℝ) (a : Omega d n) :
    piβ β a = Real.exp (-β * energy a) * dimV a * dimW a / Zβ d n β := by
  simp only [piβ, rho, SysBathGibbs.gibbsPow, one_mul, Zβ, Real.rpow_neg_one,
    Matrix.smul_mul, exp_sector hd hn, smul_smul, Matrix.trace_smul, smul_eq_mul,
    isotypic_dimension, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]
  ring

private theorem metropolis_balance (β x y : ℝ) :
    Real.exp (-β * x) * DaviesMFHeis.metropolis β (y-x) =
    Real.exp (-β * y) * DaviesMFHeis.metropolis β (x-y) := by
  have e (a b : ℝ) : Real.exp (-β * a) * Real.exp (-(β * (b-a))) = Real.exp (-β*b) := by
    rw [← Real.exp_add]
    congr 1
    ring
  simp only [DaviesMFHeis.metropolis, mul_min_of_nonneg _ _ (Real.exp_pos _).le, mul_one, e]
  exact min_comm _ _

private theorem chain_offdiag {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ)
    (a b : Omega d n) (h : a ≠ b) :
    (chain G β n a b).im = 0 ∧ 0 ≤ (chain G β n a b).re := by
  classical
  obtain ⟨_,edge,zero,_⟩ := theorem_3_5 d n hd hn G (DaviesMFHeis.metropolis β)
  unfold chain
  by_cases adj : Adj a b
  · obtain ⟨v,hva,hvb⟩ := adj
    rw [edge a b v h hva hvb]
    simp only [Complex.ofReal_im, Complex.ofReal_re, true_and]
    have hg : 0 < DaviesMFHeis.metropolis β (energy b - energy a) := lt_min zero_lt_one (Real.exp_pos _)
    positivity
  · simp [zero a b h adj]

private theorem chain_balance {d n : ℕ} (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ)
    (a b : Omega d n) :
    piβ β a * (chain G β n a b).re = piβ β b * (chain G β n b a).re := by
  classical
  by_cases hab : a = b
  · subst b; rfl
  obtain ⟨_,edge,zero,_⟩ := theorem_3_5 d n hd hn G (DaviesMFHeis.metropolis β)
  unfold chain
  by_cases adj : Adj a b
  · obtain ⟨v,hva,hvb⟩ := adj
    rw [edge a b v hab hva hvb, edge b a v (Ne.symm hab) hvb hva, Complex.ofReal_re, Complex.ofReal_re,
      gibbs_weight hd hn β a, gibbs_weight hd hn β b]
    have wa : (dimW a : ℝ) ≠ 0 := by exact_mod_cast (dim_pos a).2.ne'
    have wb : (dimW b : ℝ) ≠ 0 := by exact_mod_cast (dim_pos b).2.ne'
    have hz := (partition_pos hd hn β).ne'
    have hv : (dimV v : ℝ) ≠ 0 := by exact_mod_cast (dim_pos v).1.ne'
    have dd : (d : ℝ) ≠ 0 := by exact_mod_cast (show d ≠ 0 by omega)
    field_simp [wa,wb,hz,hv,dd]
    linear_combination (norm := ring_nf) (metropolis_balance β (energy a) (energy b)) *
      (dimV a : ℝ) * (dimV b : ℝ) * (dimW v : ℝ)
  · have hb : ¬Adj b a := fun ⟨v,hb,ha⟩ => adj ⟨v,ha,hb⟩
    simp [zero a b hab adj, zero b a (Ne.symm hab) hb]

theorem reversible_chain (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d)
    (β : ℝ) (_hβ : 0 < β) :
    (∀ μ : Omega d n, Lloc G β n (Pi μ) = ∑ lam : Omega d n, chain G β n lam μ • Pi lam) ∧
    (∀ lam μ : Omega d n, (chain G β n lam μ).im = 0) ∧
    (∀ lam μ : Omega d n, lam ≠ μ → 0 ≤ (chain G β n lam μ).re) ∧
    (∀ lam : Omega d n, ∑ μ : Omega d n, chain G β n lam μ = 0) ∧
    (∀ lam : Omega d n, 0 < piβ β lam) ∧ ∑ lam : Omega d n, piβ β lam = 1 ∧
    ∀ lam μ : Omega d n,
      piβ β lam * (chain G β n lam μ).re = piβ β μ * (chain G β n μ lam).re := by
  classical
  have diag := (theorem_3_5 d n hd hn G (DaviesMFHeis.metropolis β)).2.2.2
  refine ⟨local_expansion hd hn G β, ?_, fun a b h => (chain_offdiag hd hn G β a b h).2,
    ?_, ?_, ?_, chain_balance hd hn G β⟩
  · intro a b
    by_cases h : a=b
    · subst b
      change (chainW _ _ _ _ _).im = _
      rw [diag a, Complex.neg_im, Complex.im_sum]
      simp only [neg_eq_zero]
      apply Finset.sum_eq_zero
      intro k hk
      exact (chain_offdiag hd hn G β a k (Finset.ne_of_mem_erase hk).symm).1
    · exact (chain_offdiag hd hn G β a b h).1
  · intro a
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ a)]
    change _ + chainW _ _ _ _ _ = _
    rw [diag a]
    exact add_neg_cancel _
  · intro a
    rw [gibbs_weight hd hn]
    obtain ⟨hv,hw⟩ := dim_pos a
    have hz := partition_pos hd hn β
    positivity
  · simp_rw [gibbs_weight hd hn β]
    rw [← Finset.sum_div, ← partition_sum hd hn, div_self (partition_pos hd hn β).ne']

end InterchangePort

open MFInterchange
theorem solution (d n : ℕ) (hd : 2 ≤ d) (hn : 2 ≤ n) (G : GellMann d) (β : ℝ)
    (hβ : 0 < β) :
    (∀ μ : Omega d n, Lloc G β n (Pi μ) = ∑ lam : Omega d n, chain G β n lam μ • Pi lam) ∧
    (∀ lam μ : Omega d n, (chain G β n lam μ).im = 0) ∧
    (∀ lam μ : Omega d n, lam ≠ μ → 0 ≤ (chain G β n lam μ).re) ∧
    (∀ lam : Omega d n, ∑ μ : Omega d n, chain G β n lam μ = 0) ∧
    (∀ lam : Omega d n, 0 < piβ β lam) ∧ ∑ lam : Omega d n, piβ β lam = 1 ∧
    ∀ lam μ : Omega d n,
      piβ β lam * (chain G β n lam μ).re = piβ β μ * (chain G β n μ lam).re := InterchangePort.reversible_chain d n hd hn G β hβ
