-- Prove2me | Definitions.hex_57.hex_e7.Def_Chemotaxis_Wiener_WeightedL1Eval
-- name    : Chemotaxis_Wiener_WeightedL1Eval
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-12-15T21:41:53.540057+00:00
-- url     : https://prove2.me/theorems/57e71a33-733d-527c-bd9f-8ce7f463fd66
-- title:
--   Fourier Synthesis on the Circle of Period Two
-- statement:
--   Let $\mathbb T_2=\mathbb R/2\mathbb Z$ and let $A^r$, for $r\in\mathbb N$, denote the space of complex sequences on $\mathbb Z$ that are absolutely summable with weight $(1+|n|)^r$. At $r=0$ the norm is $\|a\|_{A^0}=\sum_{n\in\mathbb Z}|a_n|$. The coefficient map $a\mapsto a_n$ is complex linear and satisfies $|a_n|\le\|a\|_{A^0}$. Fourier synthesis is defined by
--   $$
--   (Ea)(x)=\sum_{n\in\mathbb Z}a_n e^{i\pi nx},\qquad x\in\mathbb T_2.
--   $$
--   Each summand has supremum norm $|a_n|$. The series is absolutely summable in $C(\mathbb T_2;\mathbb C)$, and $E$ is complex linear with $\|Ea\|_\infty\le\|a\|_{A^0}$. Convolution is homogeneous under scalar multiplication in the left argument and gives each $A^r$ a complex normed algebra structure, with scalars acting through multiples of the convolution unit. The compatible rational normed algebra structure is obtained by restriction of scalars. The Kronecker sequence $\delta_n$ is one at $n$ and zero elsewhere, has norm one in $A^0$, and satisfies $\delta_m*\delta_n=\delta_{m+n}$ with unit $\delta_0$. The expansion $\sum_n a_n\delta_n$ is absolutely summable with sum $a$, and finitely supported sequences are dense in $A^0$. Their inclusion, coefficient extraction, and finite Fourier synthesis agree with the corresponding sequence and function operations. The Fourier characters multiply by addition of their indices and $E\delta_n=e^{i\pi n x}$. The map $E$ preserves products, the unit, and scalars. Evaluation at each point defines a continuous linear functional and an algebra homomorphism on $A^0$. Continuous functions on $\mathbb T_2$ are integrable, and each Fourier coefficient defines a continuous complex linear functional bounded in modulus by the supremum norm of the function.
--
--   These objects identify convolution operations on absolutely summable coefficients with pointwise operations on continuous periodic functions and provide bounded maps for extracting coefficients and evaluating synthesized functions.
-- source:
--   Chemotaxis/Wiener/WeightedL1Eval.lean, lines 26-449, Chemotaxis Lean formalization, commit 061d14ba9daa3a7c1e52ddb97cc45d8ea77b7fb2

import Definitions.hex_1f.hex_5d.Def_Chemotaxis_Wiener_WeightedL1Complete
import Mathlib

set_option maxSynthPendingDepth 3

section
open scoped BigOperators
open MeasureTheory
noncomputable section
namespace Chemotaxis.Wiener
namespace WA
/-- The base circle `AddCircle 2`. -/
abbrev Circ := AddCircle (2 : ℝ)
instance : Fact (0 < (2 : ℝ)) := ⟨by norm_num⟩
/-- For `r = 0`, the weight is `1`, so the underlying sequence is absolutely
summable: `Summable (fun n => ‖a.toFun n‖)`. -/
theorem summable_norm_toFun (a : WA 0) : Summable (fun n => ‖a.toFun n‖) := by
  have h := a.mem
  rw [MemW] at h
  refine h.congr ?_
  intro n; simp [wWeight]
/-- `‖a‖ = ∑' n, ‖a.toFun n‖` at `r = 0`. -/
theorem norm_eq_tsum_norm (a : WA 0) : ‖a‖ = ∑' n, ‖a.toFun n‖ := by
  rw [norm_def, wNorm]
  refine tsum_congr ?_
  intro n; simp [wWeight]
/-- The `n`-th coefficient as a linear map. -/
def coeff0Lin (n : ℤ) : WA 0 →ₗ[ℂ] ℂ where
  toFun a := a.toFun n
  map_add' a b := by simp
  map_smul' c a := by simp
/-- The coefficient bound: `‖a.toFun n‖ ≤ ‖a‖`. -/
theorem norm_coeff_le (n : ℤ) (a : WA 0) : ‖a.toFun n‖ ≤ ‖a‖ := by
  rw [norm_eq_tsum_norm]
  exact (summable_norm_toFun a).le_tsum n (fun m _ => norm_nonneg _)
/-- The coefficient CLM. -/
def coeff0CLM (n : ℤ) : WA 0 →L[ℂ] ℂ :=
  (coeff0Lin n).mkContinuous 1 (fun a => by
    simpa [coeff0Lin] using norm_coeff_le n a)
@[simp] theorem coeff0CLM_apply (n : ℤ) (a : WA 0) : coeff0CLM n a = a.toFun n := rfl
/-- The term family `n ↦ a.toFun n • fourier n` in `C(Circ, ℂ)`. -/
def evalTerm (a : WA 0) (n : ℤ) : C(Circ, ℂ) := a.toFun n • fourier n
/-- The norm of the `n`-th term equals `‖a.toFun n‖` (`fourier_norm = 1`). -/
theorem norm_evalTerm (a : WA 0) (n : ℤ) : ‖evalTerm a n‖ = ‖a.toFun n‖ := by
  rw [evalTerm, norm_smul, fourier_norm, mul_one]
/-- The term family is summable in `C(Circ, ℂ)` (absolute summability). -/
theorem summable_evalTerm (a : WA 0) : Summable (evalTerm a) := by
  refine Summable.of_norm ?_
  refine (summable_norm_toFun a).congr ?_
  intro n; rw [norm_evalTerm]
/-- The synthesised continuous function `evalFun a = ∑' n, a.toFun n • fourier n`. -/
def evalFun (a : WA 0) : C(Circ, ℂ) := ∑' n, evalTerm a n
/-- Additivity of `evalFun`. -/
theorem evalFun_add (a b : WA 0) : evalFun (a + b) = evalFun a + evalFun b := by
  rw [evalFun, evalFun, evalFun, ← (summable_evalTerm a).tsum_add (summable_evalTerm b)]
  refine tsum_congr ?_
  intro n
  rw [evalTerm, evalTerm, evalTerm, add_toFun, Pi.add_apply, add_smul]
/-- ℂ-scalar homogeneity of `evalFun`. -/
theorem evalFun_smul (c : ℂ) (a : WA 0) : evalFun (c • a) = c • evalFun a := by
  rw [evalFun, evalFun, ← (summable_evalTerm a).tsum_const_smul c]
  refine tsum_congr ?_
  intro n
  rw [evalTerm, evalTerm, smul_toFun, Pi.smul_apply, smul_assoc]
/-- The synthesis as a linear map. -/
def evalLinₗ : WA 0 →ₗ[ℂ] C(Circ, ℂ) where
  toFun := evalFun
  map_add' := evalFun_add
  map_smul' := evalFun_smul
/-- The synthesis norm bound `‖evalFun a‖ ≤ ‖a‖`. -/
theorem evalFun_norm_le (a : WA 0) : ‖evalFun a‖ ≤ ‖a‖ := by
  rw [evalFun]
  refine le_trans (norm_tsum_le_tsum_norm ?_) ?_
  · refine (summable_norm_toFun a).congr ?_
    intro n; rw [norm_evalTerm]
  · rw [norm_eq_tsum_norm]
    refine le_of_eq (tsum_congr ?_)
    intro n; rw [norm_evalTerm]
/-- The synthesis CLM `evalLin : WA 0 →L[ℂ] C(Circ, ℂ)`. -/
def evalLin : WA 0 →L[ℂ] C(Circ, ℂ) :=
  evalLinₗ.mkContinuous 1 (fun a => by simpa [evalLinₗ] using evalFun_norm_le a)
@[simp] theorem evalLin_apply (a : WA 0) : evalLin a = evalFun a := rfl
/-- Convolution pulls a left scalar out: `wConv (c • a) b = c • wConv a b`. -/
theorem wConv_smul_left (c : ℂ) (a b : ℤ → ℂ) :
    wConv (c • a) b = c • wConv a b := by
  funext n
  change (∑' m, (c • a) m * b (n - m)) = c • (∑' m, a m * b (n - m))
  rw [smul_eq_mul, ← tsum_mul_left]
  refine tsum_congr ?_
  intro m; rw [Pi.smul_apply, smul_eq_mul]; ring
/-- `WA r` is a `ℂ`-algebra (algebraMap `c ↦ c • 1`). -/
noncomputable instance algebraInst {r : ℕ} : Algebra ℂ (WA r) :=
  Algebra.ofModule
    (fun c a b => by
      apply WA.ext
      simp only [smul_toFun, mul_toFun, smul_toFun]
      exact wConv_smul_left c a.toFun b.toFun)
    (fun c a b => by
      apply WA.ext
      simp only [smul_toFun, mul_toFun, smul_toFun]
      rw [wConv_comm (mem0 a) (memW_smul c (mem0 b)), wConv_smul_left,
        wConv_comm (mem0 b) (mem0 a)])
@[simp] theorem algebraMap_toFun {r : ℕ} (c : ℂ) :
    (algebraMap ℂ (WA r) c).toFun = c • wOne := rfl
/-- `WA r` is a `ℂ`-normed algebra. -/
noncomputable instance normedAlgebraInst {r : ℕ} : NormedAlgebra ℂ (WA r) where
  norm_smul_le c a := by
    rw [norm_def, norm_def, smul_toFun, wNorm_smul]
/-- The Kronecker delta sequence at `n`. -/
def deltaSeq (n : ℤ) : ℤ → ℂ := fun k => if k = n then 1 else 0
/-- Kronecker deltas are finitely supported, hence in `MemW 0`. -/
theorem memW_deltaSeq (n : ℤ) : MemW 0 (deltaSeq n) := by
  rw [MemW]
  apply summable_of_hasFiniteSupport
  apply Set.Finite.subset (Set.finite_singleton n)
  intro k hk
  simp only [Function.mem_support, Set.mem_singleton_iff] at *
  by_contra hne
  apply hk; simp [deltaSeq, hne]
/-- The bundled Kronecker delta in `WA 0`. -/
def delta (n : ℤ) : WA 0 := ⟨deltaSeq n, memW_deltaSeq n⟩
@[simp] theorem delta_toFun (n : ℤ) : (delta n).toFun = deltaSeq n := rfl
/-- `delta 0 = 1` (the convolution unit `wOne`). -/
theorem delta_zero : delta 0 = (1 : WA 0) := by
  apply WA.ext; funext k; simp [delta, deltaSeq, wOne]
/-- Convolution of two Kronecker deltas: `delta m * delta n = delta (m + n)`. -/
theorem delta_mul (m n : ℤ) : delta m * delta n = delta (m + n) := by
  apply WA.ext; funext k
  rw [mul_toFun, delta_toFun, delta_toFun, delta_toFun]
  change (∑' j, deltaSeq m j * deltaSeq n (k - j)) = deltaSeq (m + n) k
  rw [tsum_eq_single m]
  · change (if m = m then (1:ℂ) else 0) * (if k - m = n then 1 else 0) = if k = m + n then 1 else 0
    rw [if_pos rfl, one_mul]
    by_cases h : k = m + n
    · rw [if_pos (show k - m = n by omega), if_pos h]
    · rw [if_neg (show ¬ k - m = n by omega), if_neg h]
  · intro j hj
    change (if j = m then (1:ℂ) else 0) * _ = 0
    rw [if_neg hj, zero_mul]
/-- The Kronecker delta as a monoid hom `Multiplicative ℤ →* WA 0`. -/
def deltaHom : Multiplicative ℤ →* WA 0 where
  toFun x := delta (Multiplicative.toAdd x)
  map_one' := delta_zero
  map_mul' x y := by
    change delta (Multiplicative.toAdd x + Multiplicative.toAdd y) = _
    rw [delta_mul]
/-- The finite-support inclusion `ofFS : AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] WA 0`. -/
def ofFS : AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] WA 0 :=
  AddMonoidAlgebra.lift ℂ (WA 0) ℤ deltaHom
/-- `ofFS (single m b) = b • delta m`. -/
theorem ofFS_single (m : ℤ) (b : ℂ) : ofFS (AddMonoidAlgebra.single m b) = b • delta m := by
  rw [ofFS, AddMonoidAlgebra.lift_single]; rfl
/-- The combined linear map `p ↦ coeff0CLM n (ofFS p)`. -/
def coeffOfFSLin (n : ℤ) : AddMonoidAlgebra ℂ ℤ →ₗ[ℂ] ℂ :=
  (coeff0CLM n).toLinearMap.comp ofFS.toLinearMap
@[simp] theorem coeffOfFSLin_apply (n : ℤ) (p : AddMonoidAlgebra ℂ ℤ) :
    coeffOfFSLin n p = coeff0CLM n (ofFS p) := rfl
/-- `‖delta n‖ = 1` (the Kronecker delta has unit weighted-ℓ¹ norm at `r = 0`). -/
theorem norm_delta (n : ℤ) : ‖delta n‖ = 1 := by
  rw [norm_eq_tsum_norm]
  rw [tsum_eq_single n]
  · simp [delta, deltaSeq]
  · intro j hj; simp [delta, deltaSeq, hj]
/-- The δ-expansion `n ↦ a.toFun n • delta n` is summable in `WA 0`. -/
theorem summable_deltaExpansion (a : WA 0) :
    Summable (fun n => a.toFun n • delta n) := by
  refine Summable.of_norm ?_
  refine (summable_norm_toFun a).congr ?_
  intro n; rw [norm_smul, norm_delta, mul_one]
/-- The δ-expansion of `a` sums to `a`: the `k`-th coefficient of the sum is `a.toFun k`. -/
theorem deltaExpansion_hasSum (a : WA 0) :
    HasSum (fun n => a.toFun n • delta n) a := by
  obtain ⟨s, hs⟩ := summable_deltaExpansion a
  have hcoeff : ∀ k : ℤ, s.toFun k = a.toFun k := by
    intro k
    have hmap : HasSum (fun n => coeff0CLM k (a.toFun n • delta n)) (coeff0CLM k s) :=
      (coeff0CLM k).hasSum hs
    have hval : ∀ n, coeff0CLM k (a.toFun n • delta n) = if k = n then a.toFun n else 0 := by
      intro n
      rw [map_smul, coeff0CLM_apply, delta_toFun, deltaSeq, smul_eq_mul]
      by_cases h : k = n
      · rw [if_pos h, if_pos h, mul_one]
      · rw [if_neg h, if_neg h, mul_zero]
    have hmap2 : HasSum (fun n => if k = n then a.toFun n else 0) (coeff0CLM k s) := by
      refine hmap.congr_fun ?_
      intro n; rw [hval]
    have hsingle : HasSum (fun n => if k = n then a.toFun n else 0) (a.toFun k) := by
      have h0 : (fun n => if k = n then a.toFun n else 0)
          = (fun n => if n = k then a.toFun k else 0) := by
        funext n; by_cases h : k = n
        · rw [if_pos h, if_pos h.symm, h]
        · rw [if_neg h, if_neg (fun hh => h hh.symm)]
      rw [h0]; simpa using hasSum_ite_eq k (a.toFun k)
    have := hmap2.unique hsingle
    simpa [coeff0CLM_apply] using this
  have hsa : s = a := WA.ext (funext hcoeff)
  rw [hsa] at hs; exact hs
/-- **Finite-support density.** The range of `ofFS` is dense in `WA 0`. -/
theorem dense_ofFS : DenseRange ofFS := by
  intro a
  refine mem_closure_of_tendsto (deltaExpansion_hasSum a) ?_
  refine Filter.Eventually.of_forall (fun s => ?_)
  refine ⟨∑ n ∈ s, AddMonoidAlgebra.single n (a.toFun n), ?_⟩
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro n _; rw [ofFS_single]
/-- `fourier (m + n) = fourier m * fourier n` as continuous maps. -/
theorem fourier_mul (m n : ℤ) :
    (fourier (m + n) : C(Circ, ℂ)) = fourier m * fourier n := by
  ext x; rw [ContinuousMap.mul_apply]; exact fourier_add
/-- The exponential characters as a monoid hom `Multiplicative ℤ →* C(Circ, ℂ)`. -/
def fourierHom : Multiplicative ℤ →* C(Circ, ℂ) where
  toFun x := fourier (Multiplicative.toAdd x)
  map_one' := by change (fourier 0 : C(Circ, ℂ)) = 1; ext x; simp
  map_mul' x y := by
    change (fourier (Multiplicative.toAdd x + Multiplicative.toAdd y) : C(Circ, ℂ)) = _
    rw [fourier_mul]
/-- The finite-support evaluation as an algebra hom `AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] C(Circ, ℂ)`. -/
def evalFS : AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] C(Circ, ℂ) :=
  AddMonoidAlgebra.lift ℂ (C(Circ, ℂ)) ℤ fourierHom
/-- `evalFS (single m b) = b • fourier m`. -/
theorem evalFS_single (m : ℤ) (b : ℂ) :
    evalFS (AddMonoidAlgebra.single m b) = b • fourier m := by
  rw [evalFS, AddMonoidAlgebra.lift_single]; rfl
/-- `evalLin` on the delta basis: `evalLin (delta n) = fourier n`. -/
theorem evalLin_delta (n : ℤ) : evalLin (delta n) = fourier n := by
  rw [evalLin_apply, evalFun]
  rw [tsum_eq_single n]
  · rw [evalTerm, delta_toFun, deltaSeq, if_pos rfl, one_smul]
  · intro j hj
    rw [evalTerm, delta_toFun, deltaSeq, if_neg hj, zero_smul]
/-- `evalLin ∘ ofFS = evalFS` on singles (both linear, used for the dense identity). -/
theorem evalLin_ofFS_single (m : ℤ) (b : ℂ) :
    evalLin (ofFS (AddMonoidAlgebra.single m b)) = evalFS (AddMonoidAlgebra.single m b) := by
  rw [ofFS_single, evalFS_single, map_smul, evalLin_delta]
/-- The composite `evalLin ∘ ofFS` agrees with `evalFS` (linear extension). -/
theorem evalLin_ofFS (p : AddMonoidAlgebra ℂ ℤ) : evalLin (ofFS p) = evalFS p := by
  induction p using AddMonoidAlgebra.induction_linear with
  | zero => rw [map_zero, map_zero, map_zero]
  | add p q hp hq => rw [map_add, map_add, map_add, hp, hq]
  | single m b => rw [evalLin_ofFS_single]
/-- Multiplicativity of `evalLin`. -/
theorem evalLin_mul (a b : WA 0) : evalLin (a * b) = evalLin a * evalLin b := by
  refine DenseRange.induction_on₂ dense_ofFS ?_ ?_ a b
  · have h₁ : Continuous fun q : WA 0 × WA 0 => evalLin (q.1 * q.2) :=
      evalLin.continuous.comp (continuous_fst.mul continuous_snd)
    have h₂ : Continuous fun q : WA 0 × WA 0 => evalLin q.1 * evalLin q.2 :=
      (evalLin.continuous.comp continuous_fst).mul (evalLin.continuous.comp continuous_snd)
    exact isClosed_eq h₁ h₂
  · intro p q
    rw [← map_mul ofFS, evalLin_ofFS, evalLin_ofFS, evalLin_ofFS, map_mul]
/-- `evalLin` preserves `1`. -/
theorem evalLin_one : evalLin (1 : WA 0) = 1 := by
  rw [← delta_zero, evalLin_delta]
  ext x; simp
/-- `evalLin` commutes with the algebra map. -/
theorem evalLin_commutes (c : ℂ) :
    evalLin (algebraMap ℂ (WA 0) c) = algebraMap ℂ (C(Circ, ℂ)) c := by
  rw [Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one, map_smul, evalLin_one]
/-- The synthesis algebra hom `evalC : WA 0 →A[ℂ] C(Circ, ℂ)`. -/
def evalC : WA 0 →A[ℂ] C(Circ, ℂ) where
  toFun := evalLin
  map_zero' := evalLin.map_zero
  map_add' := evalLin.map_add
  map_one' := evalLin_one
  map_mul' := evalLin_mul
  commutes' := evalLin_commutes
  cont := evalLin.continuous
@[simp] theorem evalC_apply (a : WA 0) : evalC a = evalLin a := rfl
/-- `WA 0` is a `ℚ`-algebra (via `ℚ →+* ℂ →+* WA 0`). -/
noncomputable instance algebraRatInst : Algebra ℚ (WA 0) :=
  RingHom.toAlgebra ((algebraMap ℂ (WA 0)).comp (algebraMap ℚ ℂ))
/-- The `ℚ`-scalar action on `WA 0` factors through `ℂ`. -/
instance : IsScalarTower ℚ ℂ (WA 0) :=
  IsScalarTower.of_algebraMap_eq (fun q => by
    show (algebraMap ℚ (WA 0)) q = _
    rw [RingHom.algebraMap_toAlgebra, RingHom.comp_apply])
/-- `WA 0` is a `ℚ`-normed algebra. -/
noncomputable instance normedAlgebraRatInst : NormedAlgebra ℚ (WA 0) where
  norm_smul_le q a := by
    rw [← smul_one_smul ℂ q a, Rat.smul_one_eq_cast, norm_smul, Complex.norm_ratCast,
      ← Real.norm_eq_abs, Rat.norm_cast_real]
/-- Point evaluation `evalAt x : WA 0 →ₐ[ℂ] ℂ` (eval-at-`x` ∘ `evalC`). -/
def evalAtAlg (x : Circ) : WA 0 →ₐ[ℂ] ℂ :=
  (ContinuousMap.evalAlgHom ℂ ℂ x).comp evalC.toAlgHom
/-- Point evaluation as a ring hom. -/
def evalAt (x : Circ) : WA 0 →+* ℂ := (evalAtAlg x).toRingHom
@[simp] theorem evalAt_apply (x : Circ) (a : WA 0) : evalAt x a = evalLin a x := rfl
/-- Every `g : C(Circ, ℂ)` is integrable w.r.t. `haarAddCircle` (continuous on a finite measure). -/
theorem integrable_coe (g : C(Circ, ℂ)) :
    Integrable (fun x : Circ => g x) AddCircle.haarAddCircle := by
  refine Integrable.of_bound g.continuous.aestronglyMeasurable ‖g‖ ?_
  filter_upwards with x; exact g.norm_coe_le_norm x
/-- **Coefficient norm bound.** `‖fourierCoeff (g) n‖ ≤ ‖g‖` (normalized Haar measure). -/
theorem fourierCoeff_norm_le (g : C(Circ, ℂ)) (n : ℤ) :
    ‖fourierCoeff (T := (2 : ℝ)) (fun x : Circ => g x) n‖ ≤ ‖g‖ := by
  rw [fourierCoeff]
  have hbound : ∀ᵐ x ∂(AddCircle.haarAddCircle (T := (2:ℝ))),
      ‖fourier (-n) x • g x‖ ≤ ‖g‖ := by
    filter_upwards with x
    rw [norm_smul, fourier_apply, Circle.norm_coe, one_mul]
    exact g.norm_coe_le_norm x
  have h := norm_integral_le_of_norm_le_const (μ := AddCircle.haarAddCircle) hbound
  rwa [probReal_univ, mul_one] at h
/-- The Fourier coefficient as a linear functional on `C(Circ, ℂ)`. -/
def fourierCoeffLin (n : ℤ) : C(Circ, ℂ) →ₗ[ℂ] ℂ where
  toFun g := fourierCoeff (T := (2 : ℝ)) (fun x : Circ => g x) n
  map_add' f g := by
    have h := fourierCoeff.add (integrable_coe f) (integrable_coe g)
    exact congrFun h n
  map_smul' c f := by
    change fourierCoeff (T := (2:ℝ)) (fun x => (c • f) x) n = c • _
    have : (fun x : Circ => (c • f) x) = c • (fun x : Circ => f x) := by
      funext x; rw [ContinuousMap.smul_apply]; rfl
    rw [this, fourierCoeff.const_smul]
/-- The Fourier coefficient as a continuous linear functional. -/
def fourierCoeffCLM (n : ℤ) : C(Circ, ℂ) →L[ℂ] ℂ :=
  (fourierCoeffLin n).mkContinuous 1 (fun g => by
    simpa [fourierCoeffLin] using fourierCoeff_norm_le g n)
@[simp] theorem fourierCoeffCLM_apply (n : ℤ) (g : C(Circ, ℂ)) :
    fourierCoeffCLM n g = fourierCoeff (T := (2 : ℝ)) (fun x : Circ => g x) n := rfl
end WA
end Chemotaxis.Wiener
end
end


