-- Prove2me | solution 1 for MFHeisGibbs.zero_temperature_gap_order
-- status  : ACCEPTED   (prove)
-- author  : @joaobasso
-- created : 2026-12-11T07:20:48.036717+00:00
-- url     : https://prove2.me/submissions/8bc40653-c35a-4fc5-9703-8fd202bb2341

/- Adapted from Formal Papers, PaperLib and Tau Ceti. Apache 2.0.
Copyright (c) 2026 The PaperLib contributors and The Tau Ceti contributors. -/
import Mathlib
import Definitions.hex_ed.hex_66.Def_MFHeisGibbs_Generators
import Definitions.hex_c9.hex_83.Def_MFHeisGibbs_Mixing
import Theorems.hex_c2.hex_a8.Thm_BenyOreshkov_AQEC_traceNorm_dual
import Theorems.hex_25.hex_f2.Thm_MFHeisGibbs_theorem_3
noncomputable section
set_option maxHeartbeats 2400000

section
open scoped ComplexConjugate Matrix
namespace Matrix
variable {𝕜 m n l : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]

/-- The explicit squared Frobenius norm `‖A‖_F² = ∑ i, ∑ j, ‖A i j‖²` of a matrix
`A : Matrix m n 𝕜`, callable without opening a scoped `Norm` instance. -/
def frobNormSqOf (A : Matrix m n 𝕜) : ℝ :=
  ∑ i, ∑ j, ‖A i j‖ ^ 2

/-- Definitional unfolding of `Matrix.frobNormSqOf`. -/
theorem frobNormSqOf_def (A : Matrix m n 𝕜) :
    frobNormSqOf A = ∑ i, ∑ j, ‖A i j‖ ^ 2 := by
  rfl

/-- The explicit Frobenius norm `‖A‖_F = √(∑ i, ∑ j, ‖A i j‖²)` of a matrix
`A : Matrix m n 𝕜`, callable without opening a scoped `Norm` instance. -/
def frobNormOf (A : Matrix m n 𝕜) : ℝ :=
  Real.sqrt (frobNormSqOf A)

/-- Definitional unfolding of `Matrix.frobNormOf`. -/
theorem frobNormOf_def (A : Matrix m n 𝕜) :
    frobNormOf A = Real.sqrt (frobNormSqOf A) := by
  rfl

open scoped Matrix.Norms.Frobenius in
/-- `Matrix.frobNormOf` coincides with the scoped Mathlib Frobenius norm. -/
theorem frobNormOf_eq_frobenius_norm (A : Matrix m n 𝕜) :
    frobNormOf A = ‖A‖ := by
  rw [frobNormOf_def, frobNormSqOf_def, frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [Real.rpow_two]

theorem re_trace_conjTranspose_mul_self (A : Matrix m n 𝕜) :
    RCLike.re (Aᴴ * A).trace = frobNormSqOf A := by
  change RCLike.re (∑ j, ∑ i, conj (A i j) * A i j) = ∑ i, ∑ j, ‖A i j‖ ^ 2
  rw [Finset.sum_comm (f := fun i j ↦ ‖A i j‖ ^ 2)]
  simp only [map_sum, RCLike.conj_mul, ← RCLike.ofReal_pow, RCLike.ofReal_re]
end Matrix
end

section
open Matrix WildeQIT
open scoped MatrixOrder ComplexOrder Matrix.Norms.L2Operator
namespace PhaseDiagram.ColdHeat

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem traceNorm_add_le (A B : Matrix ι ι ℂ) :
    traceNorm (A+B) ≤ traceNorm A + traceNorm B := by
  obtain ⟨W,hW,hw⟩ := (BenyOreshkov.AQEC.traceNorm_dual (A+B)).1.1
  rw [hw,Matrix.add_mul,Matrix.trace_add]
  exact (norm_add_le _ _).trans (add_le_add
    ((BenyOreshkov.AQEC.traceNorm_dual A).1.2 ⟨W,hW,rfl⟩)
    ((BenyOreshkov.AQEC.traceNorm_dual B).1.2 ⟨W,hW,rfl⟩))

theorem traceNorm_smul (c : ℂ) (A : Matrix ι ι ℂ) :
    traceNorm (c • A) = ‖c‖ * traceNorm A := by
  change (CFC.abs (c • A)).trace.re = ‖c‖ * (CFC.abs A).trace.re
  rw [CFC.abs_smul,Matrix.trace_smul,Complex.real_smul,Complex.mul_re]
  simp

theorem traceNorm_neg (A : Matrix ι ι ℂ) : traceNorm (-A) = traceNorm A := by
  simpa using traceNorm_smul (-1) A
end PhaseDiagram.ColdHeat
end

section
open Matrix MFHeisGibbs
namespace PhaseDiagram

/-- The mission defines the adjoint by matrix units. This is its trace duality formula. -/
theorem hsAdjoint_trace {n : ℕ} (L : Module.End ℂ (Op n)) (A B : Op n) :
    (Aᴴ * hsAdjoint L B).trace = ((L A)ᴴ * B).trace := by
  have single (i j : Fin n → Bool) (z : ℂ) : Matrix.single i j z = z • Matrix.single i j (1 : ℂ) := by
    rw [Matrix.smul_single, smul_eq_mul, mul_one]
  have entry (i j : Fin n → Bool) (z : ℂ) :
      ((Matrix.single i j z)ᴴ * hsAdjoint L B).trace = ((L (Matrix.single i j z))ᴴ * B).trace := by
    simp only [single i j z, map_smul, Matrix.conjTranspose_smul, Matrix.smul_mul, Matrix.trace_smul]
    simp [Matrix.trace_single_mul, hsAdjoint]
  rw [Matrix.matrix_eq_sum_single A]
  simp only [map_sum, Matrix.conjTranspose_sum, Finset.sum_mul, Matrix.trace_sum, entry]
end PhaseDiagram
end

section
open Matrix MFHeisGibbs
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram

open scoped Matrix.Norms.L2Operator in
private theorem trace_norm_continuous {n : ℕ} : Continuous (WildeQIT.traceNorm (m := Fin n → Bool) (n := Fin n → Bool)) := by
  change Continuous (fun Y : Op n => (CFC.abs Y).trace.re)
  exact Complex.continuous_re.comp CFC.continuous_abs.matrix_trace

open scoped Matrix.Norms.Frobenius in
/-- In finite dimension the worst-case output distance is bounded for any
fixed linear evolution, including on a nonfaithful stationary state. -/
theorem cold_distance_bddAbove {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ) :
    BddAbove {r : ℝ | ∃ η : Op n, IsState η ∧
      r = (1/2)*WildeQIT.traceNorm (schrodFlow L t η - rhoInf n)} := by
  let F := fun B : Op n => (1/2 : ℝ)*WildeQIT.traceNorm (schrodFlow L t (Bᴴ*B) - rhoInf n)
  have flow : Continuous (schrodFlow L t) := by
    unfold schrodFlow
    fun_prop
  have cont : Continuous F := by
    apply continuous_const.mul
    apply trace_norm_continuous.comp
    exact (flow.comp (continuous_id.matrix_conjTranspose.mul continuous_id)).sub continuous_const
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0 : Op n) 1).bddAbove_image cont.continuousOn
  refine ⟨M,?_⟩
  rintro r ⟨η,hη,rfl⟩
  obtain ⟨B,hB⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hη.1.nonneg
  change η = Bᴴ*B at hB
  have normB : ‖B‖ = 1 := by
    rw [← Matrix.frobNormOf_eq_frobenius_norm, Matrix.frobNormOf_def,
      ← Matrix.re_trace_conjTranspose_mul_self, ← hB, hη.2]
    norm_num
  exact hM ⟨B, by simp [Metric.mem_closedBall, normB], by simp only [F,← hB]⟩
end PhaseDiagram
end

section
open Matrix MFHeisGibbs
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram

/-- A nonzero traceless Hermitian fluctuation is a positive multiple of
the difference of two density matrices. Their trace distance is one. -/
theorem jordan_state_pair {n : ℕ} (Y : Op n) (hY : Y.IsHermitian)
    (ht : Y.trace = 0) (hn : Y ≠ 0) :
    ∃ (p : ℝ) (η ξ : Op n), 0 < p ∧ IsState η ∧ IsState ξ ∧
      Y = (p : ℂ) • (η - ξ) ∧ WildeQIT.traceNorm Y = 2*p := by
  let P : Op n := Y⁺
  let N : Op n := Y⁻
  have hP : P.PosSemidef := (CFC.posPart_nonneg Y).posSemidef
  have hN : N.PosSemidef := (CFC.negPart_nonneg Y).posSemidef
  have sub : P - N = Y := CFC.posPart_sub_negPart Y hY.isSelfAdjoint
  have eq : P.trace = N.trace := sub_eq_zero.mp (by rw [← Matrix.trace_sub, sub,ht])
  have nz : P.trace ≠ 0 := by
    intro hz
    rw [hP.trace_eq_zero_iff.mp hz,hN.trace_eq_zero_iff.mp (eq ▸ hz),sub_zero] at sub
    exact hn sub.symm
  let p := P.trace.re
  have cp : (p : ℂ) = P.trace := Complex.ext rfl (Complex.nonneg_iff.mp hP.trace_nonneg).2
  have hp : 0 < p := lt_of_le_of_ne (Complex.nonneg_iff.mp hP.trace_nonneg).1 (by
    intro z
    apply nz
    rw [← cp, ← z, Complex.ofReal_zero])
  let η := ((p : ℂ)⁻¹) • P
  let ξ := ((p : ℂ)⁻¹) • N
  have hc : (p : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hp.ne'
  have ic : (0 : ℂ) ≤ (p : ℂ)⁻¹ := by rw [← Complex.ofReal_inv]; exact_mod_cast (inv_pos.mpr hp).le
  have density (D : Op n) (hD : D.PosSemidef) (tr : D.trace = (p : ℂ)) :
      IsState ((p : ℂ)⁻¹ • D) := ⟨hD.smul ic,by rw [Matrix.trace_smul,smul_eq_mul,tr,inv_mul_cancel₀ hc]⟩
  refine ⟨p,η,ξ,hp,density _ hP cp.symm,density _ hN (eq.symm.trans cp.symm),?_,?_⟩
  · simp only [η,ξ,← smul_sub,smul_smul,mul_inv_cancel₀ hc,one_smul,sub]
  · change (CFC.abs Y).trace.re = 2*p
    rw [← CFC.posPart_add_negPart Y hY.isSelfAdjoint,Matrix.trace_add,Complex.add_re]
    change P.trace.re + N.trace.re = 2*P.trace.re
    rw [← eq]
    ring
end PhaseDiagram
end

section
open Matrix MFHeisGibbs
namespace PhaseDiagram.ColdHeat

theorem superMatrix_apply {n : ℕ} (A : Module.End ℂ (Op n)) (X : Op n)
    (p : (Fin n → Bool) × (Fin n → Bool)) :
    ∑ q, superMatrix A p q * X q.1 q.2 = A X p.1 p.2 := by
  classical
  conv_rhs => rw [Matrix.matrix_eq_sum_single X]
  simp only [map_sum,Matrix.sum_apply,Fintype.sum_prod_type,superMatrix,Matrix.of_apply]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [show Matrix.single i j (X i j) = X i j • Matrix.single i j (1:ℂ) by
    rw [Matrix.smul_single,smul_eq_mul,mul_one],map_smul,Matrix.smul_apply,smul_eq_mul,mul_comm]

open scoped Matrix.Norms.Operator in
/-- Each eigenmode of the Schrödinger generator evolves by the scalar exponential. -/
theorem schrodFlow_eigenmode {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ)
    (X : Op n) (c : ℂ) (hX : hsAdjoint L X = c • X) :
    schrodFlow L t X = Complex.exp ((t:ℂ)*c) • X := by
  classical
  let A := (t:ℂ) • superMatrix (hsAdjoint L)
  let P : Matrix ((Fin n → Bool) × (Fin n → Bool)) ((Fin n → Bool) × (Fin n → Bool)) ℂ :=
    Matrix.of fun p _ => X p.1 p.2
  have h : A * P = ((t:ℂ)*c) • P := by
    dsimp only [A]
    rw [Matrix.smul_mul]
    ext i j
    change (t:ℂ) * (∑ q, superMatrix (hsAdjoint L) i q * X q.1 q.2) =
      ((t:ℂ)*c) * X i.1 i.2
    rw [superMatrix_apply,hX,Matrix.smul_apply,smul_eq_mul,mul_assoc]
  have hc : SemiconjBy P (algebraMap ℂ _ ((t:ℂ)*c)) A := by
    rw [SemiconjBy,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,Matrix.mul_one,h]
  have he := hc.exp_right.eq.symm
  rw [← NormedSpace.algebraMap_exp_comm,Algebra.algebraMap_eq_smul_one,Matrix.mul_smul,
    Matrix.mul_one,← Complex.exp_eq_exp_ℂ] at he
  ext i j
  exact congrFun₂ he (i,j) (i,j)


/-- Linearity of the mission's explicit Schrödinger-picture evolution. -/
noncomputable def schrodFlowMap {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ) :
    Module.End ℂ (Op n) where
  toFun := schrodFlow L t
  map_add' X Y := by
    ext i j
    simp [schrodFlow,mul_add,Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp only [schrodFlow,Matrix.of_apply,Matrix.smul_apply,smul_eq_mul,RingHom.id_apply,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro k _
    ring
end PhaseDiagram.ColdHeat
end

section
open Matrix MFHeisGibbs
namespace PhaseDiagram

/-- Any traceless Hermitian fluctuation is controlled by the worst-case
distance of density matrices from equilibrium, even for a nonfaithful limit. -/
theorem hermitian_fluctuation_bound {n : ℕ} (L : Module.End ℂ (Op n)) (t : ℝ)
    (Y : Op n) (hY : Y.IsHermitian) (ht : Y.trace = 0) (hn : Y ≠ 0)
    (triangle : ∀ A B : Op n, WildeQIT.traceNorm (A-B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B)
    (scale : ∀ (z : ℂ) (A : Op n), WildeQIT.traceNorm (z • A) = ‖z‖ * WildeQIT.traceNorm A) :
    WildeQIT.traceNorm (schrodFlow L t Y) ≤ 2 * WildeQIT.traceNorm Y * dL L t := by
  obtain ⟨p,η,ξ,hp,hη,hξ,he,hm⟩ := jordan_state_pair Y hY ht hn
  let T := ColdHeat.schrodFlowMap L t
  have out : T Y = (p:ℂ) • (T η - T ξ) := by rw [he,map_smul,map_sub]
  have bound (X : Op n) (hx : IsState X) :
      (1/2)*WildeQIT.traceNorm (T X - rhoInf n) ≤ dL L t :=
    le_csSup (cold_distance_bddAbove L t) ⟨X,hx,rfl⟩
  have sum := triangle (T η - rhoInf n) (T ξ - rhoInf n)
  rw [sub_sub_sub_cancel_right] at sum
  have h : WildeQIT.traceNorm (T η - T ξ) ≤ 4 * dL L t := by
    linarith only [sum,bound η hη,bound ξ hξ]
  change WildeQIT.traceNorm (T Y) ≤ _
  rw [out,scale,Complex.norm_real,Real.norm_eq_abs,abs_of_pos hp,hm]
  linarith only [mul_le_mul_of_nonneg_left h hp.le]
end PhaseDiagram
end

section
open Matrix MFHeisGibbs
open scoped ComplexOrder MatrixOrder
namespace PhaseDiagram
private theorem fluctuation_norm_nonneg {n : ℕ} (X : Op n) : 0 ≤ WildeQIT.traceNorm X :=
  (Complex.nonneg_iff.mp (CFC.abs_nonneg X).posSemidef.trace_nonneg).1

/-- Splitting an arbitrary complex fluctuation into its Hermitian parts gives a
uniform trace-norm bound from convergence of density matrices. -/
theorem complex_fluctuation_bound {n : ℕ} (L : Module.End ℂ (Op n)) (X : Op n)
    (ht : X.trace = 0)
    (triangle : ∀ A B : Op n, WildeQIT.traceNorm (A-B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B)
    (scale : ∀ (z : ℂ) (A : Op n), WildeQIT.traceNorm (z • A) = ‖z‖ * WildeQIT.traceNorm A) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t, WildeQIT.traceNorm (schrodFlow L t X) ≤ C * dL L t := by
  let R : Op n := realPart X
  let S : Op n := imaginaryPart X
  have hR : R.trace = 0 := by
    simp [R,realPart_apply_coe,Matrix.trace_smul,Matrix.star_eq_conjTranspose,ht]
  have hS : S.trace = 0 := by
    simp [S,imaginaryPart_apply_coe,Matrix.trace_smul,Matrix.star_eq_conjTranspose,ht]
  let C := 2 * (WildeQIT.traceNorm R + WildeQIT.traceNorm S)
  refine ⟨C,mul_nonneg (by norm_num) (add_nonneg (fluctuation_norm_nonneg _) (fluctuation_norm_nonneg _)),?_⟩
  intro t
  let T := ColdHeat.schrodFlowMap L t
  have hermBound (Y : Op n) (herm : Y.IsHermitian) (tr : Y.trace = 0) :
      WildeQIT.traceNorm (T Y) ≤ 2 * WildeQIT.traceNorm Y * dL L t := by
    by_cases hn : Y = 0
    · subst Y
      simp [WildeQIT.traceNorm]
    · exact hermitian_fluctuation_bound L t Y herm tr hn triangle scale
  have sum (A B : Op n) : WildeQIT.traceNorm (A+B) ≤ WildeQIT.traceNorm A + WildeQIT.traceNorm B := by
    have neg : WildeQIT.traceNorm (-B) = WildeQIT.traceNorm B := by simpa using scale (-1) B
    simpa only [sub_neg_eq_add,neg] using triangle A (-B)
  have split : T X = T R + Complex.I • T S := by
    rw [← map_smul,← map_add]
    exact congrArg T (realPart_add_I_smul_imaginaryPart X).symm
  change WildeQIT.traceNorm (T X) ≤ C * dL L t
  rw [split]
  refine (sum _ _).trans ?_
  rw [scale,Complex.norm_I,one_mul]
  have r := hermBound R (realPart X).property.isHermitian hR
  have s := hermBound S (imaginaryPart X).property.isHermitian hS
  dsimp only [C]
  linarith only [r,s]
end PhaseDiagram
end

section
open Matrix MFHeisGibbs
open scoped MatrixOrder ComplexOrder
namespace PhaseDiagram

/-- A positive lower bound on the hitting time rules out an empty hitting set. -/
private theorem cold_hits {n : ℕ} (hn : 0 < n) {c C : ℝ} (hc : 0 < c)
    (L : Module.End ℂ (Op n)) (h : ZeroTempBounds c C L) (ε : ℝ)
    (he : 0 < ε) (hq : ε ≤ 1/4) : ∃ t, 0 ≤ t ∧ dL L t ≤ ε := by
  by_contra! empty
  have bad : {t : ℝ | 0 ≤ t ∧ dL L t ≤ ε} = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    rintro t ⟨ht,ht'⟩
    exact (empty t ht).not_ge ht'
  have t0 : tmix L ε = 0 := by simp [tmix, bad]
  have positive : 0 < Real.log (1/ε) := Real.log_pos ((lt_div_iff₀ he).mpr (by linarith))
  have upper := (h.2.2.2.2 ε he hq).1
  rw [t0] at upper
  exact (mul_pos hc (mul_pos (Nat.cast_pos.mpr hn) positive)).not_ge upper

open scoped Matrix.Norms.L2Operator in
/-- A fixed traceless Schrödinger perturbation vanishes as soon as the semigroup
can halve arbitrarily small trace-distance thresholds on all density matrices. -/
private theorem stationary_traceless_zero {n : ℕ} (hn : 0 < n) {c C : ℝ} (hc : 0 < c)
    (L : Module.End ℂ (Op n)) (h : ZeroTempBounds c C L) (Y : Op n)
    (tr : Y.trace = 0) (fixed : hsAdjoint L Y = 0) : Y = 0 := by
  obtain ⟨K,hK,control⟩ := complex_fluctuation_bound L Y tr (fun A B => by
    simpa only [sub_eq_add_neg,ColdHeat.traceNorm_neg] using ColdHeat.traceNorm_add_le A (-B)) ColdHeat.traceNorm_smul
  let p := WildeQIT.traceNorm Y
  by_contra nz
  have pos : 0 < p := by
    have habs := (CFC.abs_nonneg Y).posSemidef
    have real := Complex.nonneg_iff.mp habs.trace_nonneg
    apply lt_of_le_of_ne real.1
    intro hz
    exact nz (CFC.abs_eq_zero_iff.mp (habs.trace_eq_zero_iff.mp (Complex.ext hz.symm real.2.symm)))
  have denom : 0 < 2 * (K+1) := by linarith
  let ε := min (1/4 : ℝ) (p/(2*(K+1)))
  have he : 0 < ε := lt_min (by norm_num) (div_pos pos denom)
  obtain ⟨t,_,ht⟩ := cold_hits hn hc L h ε he (min_le_left ..)
  have le := (control t).trans (mul_le_mul_of_nonneg_left ht hK)
  have mode := ColdHeat.schrodFlow_eigenmode L t Y 0 (by simpa using fixed)
  simp only [mul_zero,Complex.exp_zero,one_smul] at mode
  rw [mode] at le
  have small := (le_div_iff₀ denom).mp (min_le_right (1/4:ℝ) (p/(2*(K+1))))
  change ε * (2*(K+1)) ≤ p at small
  change p ≤ K*ε at le
  nlinarith only [le,small,he,pos]

/-- Finite-dimensional duality turns absence of stationary traceless
perturbations into uniqueness of scalar fixed observables. -/
theorem scalarKernel_of_predual {n : ℕ} (L : Module.End ℂ (Op n)) (hone : L 1 = 0)
    (ρ : Op n) (hρ : ρ.trace = 1)
    (zero : ∀ Y : Op n, Y.trace = 0 → hsAdjoint L Y = 0 → Y = 0) : ScalarKernel L := by
  let B := hsAdjoint L + (Matrix.traceLinearMap (Fin n → Bool) ℂ ℂ).smulRight ρ
  have applyB (Y : Op n) : B Y = hsAdjoint L Y + Y.trace • ρ := rfl
  have traceB (Y : Op n) : (B Y).trace = Y.trace := by
    have dual := hsAdjoint_trace L 1 Y
    simp [hone] at dual
    simp [applyB,Matrix.trace_smul,hρ,dual]
  have injective : Function.Injective B := by
    apply (LinearMap.ker_eq_bot).mp
    apply LinearMap.ker_eq_bot'.mpr
    intro Y hy
    have ht : Y.trace = 0 := by rw [← traceB,hy]; simp
    apply zero Y ht
    simpa [applyB,ht] using hy
  have onto := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp injective
  intro X
  constructor
  · intro fixed
    let z := (Xᴴ*ρ).trace
    have eq : Xᴴ = z • (1 : Op n) := by
      apply Matrix.ext_iff_trace_mul_right.mpr
      intro Y
      obtain ⟨Z,rfl⟩ := onto Y
      have dual := hsAdjoint_trace L X Z
      simp [fixed] at dual
      rw [Matrix.smul_mul,one_mul,Matrix.trace_smul,traceB,applyB,mul_add,Matrix.trace_add,
        Matrix.mul_smul,Matrix.trace_smul,dual,zero_add]
      exact mul_comm _ _
    exact ⟨star z,by simpa using congrArg Matrix.conjTranspose eq⟩
  · rintro ⟨a,rfl⟩
    simp [hone]

/-- The quantitative zero-temperature estimates force a scalar Heisenberg kernel. -/
theorem scalarKernel_of_zeroTempBounds {n : ℕ} (hn : 0 < n) {c C : ℝ} (hc : 0 < c)
    (L : Module.End ℂ (Op n)) (hone : L 1 = 0) (h : ZeroTempBounds c C L) : ScalarKernel L :=
  scalarKernel_of_predual L hone (rhoInf n) h.2.1.2 (stationary_traceless_zero hn hc L h)

end PhaseDiagram
end

section
open Filter Topology Matrix MFHeisGibbs
namespace PhaseDiagram

private theorem cold_gap_order (L : ∀ n : ℕ, Module.End ℂ (Op n))
    (one : ∀ n, L n 1 = 0) {c C : ℝ} (hc : 0 < c) (hC : 0 < C)
    (bounds : ∀ n, 2 ≤ n → ZeroTempBounds c C (L n)) : GapOrder L 1 := by
  refine ⟨c,hc,C,hC,fun n hn => ?_⟩
  have h := bounds n hn
  refine ⟨scalarKernel_of_zeroTempBounds (by omega) hc (L n) (one n) h,?_⟩
  simpa only [Real.rpow_neg_one,← div_eq_mul_inv] using And.intro h.2.2.1 h.2.2.2.1

/-- The zero-temperature conjunct of the mission's main theorem, including
scalarity of every fixed Heisenberg observable. -/
theorem main_cold (f : ℝ → ℂ) (c₀ cm : ℝ) (hf : IsKMSFilter f) (h0 : f 0 = c₀)
    (hlim : Tendsto f atBot (𝓝 (cm : ℂ))) (hc : 0 < c₀) (hm : c₀ ≤ cm) (hm1 : cm ≤ 1)
    (s : ℝ) (hs : 0 < s) :
    GapOrder (LCinf c₀ cm) 1 ∧ GapOrder (LDinf c₀ cm) 1 ∧
      GapOrder (LFinf cm (bSigma s f)) 1 := by
  obtain ⟨c,hc',C,hC,bounds⟩ := theorem_3.2.1 c₀ hc (hm.trans hm1)
  obtain ⟨cf,hcf,Cf,hCf,filtered⟩ := theorem_3.2.2 f c₀ cm hf h0 hlim hc hm hm1 s hs
  have one {n : ℕ} (T : Module.End ℂ (Op n)) : lindbladOf T 1 = 0 := by
    simp [lindbladOf,← two_smul ℂ,smul_smul]
  exact ⟨cold_gap_order _ (fun n => one _) hc' hC (fun n hn => (bounds cm hm hm1 n hn).1),
    cold_gap_order _ (fun n => one _) hc' hC (fun n hn => (bounds cm hm hm1 n hn).2),
    cold_gap_order _ (fun n => one _) hcf hCf filtered⟩

end PhaseDiagram
end

open Filter Topology Matrix MFHeisGibbs
theorem solution : ∀ (f : ℝ → ℂ) (c₀ cm : ℝ), IsKMSFilter f → f 0 = c₀ → Tendsto f atBot (𝓝 (cm : ℂ)) →
    0 < c₀ → c₀ ≤ cm → cm ≤ 1 → ∀ s : ℝ, 0 < s →
    GapOrder (LCinf c₀ cm) 1 ∧ GapOrder (LDinf c₀ cm) 1 ∧
      GapOrder (LFinf cm (bSigma s f)) 1 := PhaseDiagram.main_cold
