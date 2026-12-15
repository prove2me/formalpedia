-- Prove2me | Definitions.hex_c0.hex_22.Def_NCQit01
-- name    : NCQit01
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T06:59:23.5185+00:00
-- url     : https://prove2.me/theorems/c022b04c-c7b8-57df-943b-8312efc03303
-- title:
--   Finite quantum registers, tensor powers and entropy
-- statement:
--   A finite register carries a positive semidefinite matrix of trace one. An isometry $V$ acts by $X \mapsto V X V^*$, and a replacement channel with output state $\tau$ acts by $X \mapsto \operatorname{tr}(X)\tau$. The formulas also cover partial traces, relabeling of basis states and classical flags.
--
--   For a state $\rho$ on a register of dimension $d>0$, the von Neumann entropy $S$ in bits satisfies
--   $$
--   S(\rho^{\otimes n})=n S(\rho),\qquad S(I_d/d)=\log_2 d
--   $$
--   for every integer $n\ge 0$. These identities and the concavity of entropy are used to compare channel outputs on finite blocks.
-- source:
--   QuAIR Team, Lean-QIT, c1d59b133b56e3d79efb11ee46a728d290f761f5 (Apache-2.0), selected declarations including QIT/Channels/Diamond.lean and https://github.com/QuAIR/Lean-QIT/blob/c1d59b133b56e3d79efb11ee46a728d290f761f5/QIT/Information/Entropy/EntropyTensorPower.lean#L799-L827. Adapted for Lean 4.33.1 in Jinzhao Wang, Noncomputability of quantum, private and classical capacities.

import Definitions.hex_7b.hex_cc.Def_QPCEntropy
import Mathlib.Data.Fintype.Prod
import Mathlib.Analysis.Matrix.Order
import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Data.Complex.Basic
import Mathlib.Data.NNReal.Basic
import Mathlib.Data.Complex.BigOperators
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.Algebra.Star.Unitary
import Mathlib.Algebra.Star.UnitaryStarAlgAut
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Multiset.Bind
import Mathlib.Data.Multiset.MapFold
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-
Copyright (c) 2026 QuAIR.
Released under the Apache 2.0 license.
Authors: QuAIR Team
Adapted from QuAIR/Lean-QIT, c1d59b133b56e3d79efb11ee46a728d290f761f5.
Selected declarations grouped for Lean 4.33.1. The original names are retained.
-/

/- QIT.Core.System -/
section
namespace QIT
universe u v

/-- Recursive finite tensor-power label type. -/
def TensorPower (a : Type u) : Nat -> Type u
  | 0 => PUnit
  | n + 1 => Prod a (TensorPower a n)

instance tensorPowerFintype {a : Type u} [Fintype a] (n : Nat) :
    Fintype (TensorPower a n) := by
  induction n with
  | zero => exact inferInstanceAs (Fintype PUnit)
  | succ n ih => exact inferInstanceAs (Fintype (Prod a (TensorPower a n)))

instance tensorPowerDecidableEq {a : Type u} [DecidableEq a] (n : Nat) :
    DecidableEq (TensorPower a n) := by
  induction n with
  | zero => exact inferInstanceAs (DecidableEq PUnit)
  | succ n ih => exact inferInstanceAs (DecidableEq (Prod a (TensorPower a n)))

end QIT
end

/- QIT.Util.Matrix -/
section
open scoped ComplexOrder MatrixOrder
namespace QIT
universe u v
noncomputable section
variable {a : Type u} {b : Type v}

/-- `Tr_A` commutes with scalar multiplication. -/
theorem partialTraceA_smul [Fintype a] (c : ℂ) (X : CMatrix (Prod a b)) :
    partialTraceA (c • X) = c • partialTraceA X := by
  ext j j'
  simp only [partialTraceA, Matrix.smul_apply, smul_eq_mul]
  exact (Finset.mul_sum _ _ _).symm

/-- Multiplication by a right Kronecker factor commutes with tracing out the
left subsystem. -/
theorem partialTraceA_mul_kronecker_one_right [Fintype a] [Fintype b] [DecidableEq a]
    (X : CMatrix (Prod a b)) (U : CMatrix b) :
    partialTraceA (a := a) (b := b) (X * Matrix.kronecker (1 : CMatrix a) U) =
      partialTraceA (a := a) (b := b) X * U := by
  ext j j'
  simp [partialTraceA, Matrix.mul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply,
    Matrix.one_apply, Fintype.sum_prod_type, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Trace pairing against `I_A ⊗ U` can be computed after tracing out `A`. -/
theorem partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right
    [Fintype a] [Fintype b] [DecidableEq a]
    (X : CMatrix (Prod a b)) (U : CMatrix b) :
    ((partialTraceA (a := a) (b := b) X) * U).trace =
      (X * Matrix.kronecker (1 : CMatrix a) U).trace := by
  rw [← partialTraceA_mul_kronecker_one_right X U]
  exact partialTraceA_trace (a := a) (b := b)
    (X * Matrix.kronecker (1 : CMatrix a) U)

/-- Trace pairing against a left identity Kronecker factor reduces to the
partial trace over the left subsystem. -/
theorem trace_kronecker_one_mul_eq_trace_mul_partialTraceA
    [Fintype a] [Fintype b] [DecidableEq a]
    (M : CMatrix (Prod a b)) (T : CMatrix b) :
    (Matrix.kronecker (1 : CMatrix a) T * M).trace =
      (T * partialTraceA (a := a) (b := b) M).trace := by
  calc
    (Matrix.kronecker (1 : CMatrix a) T * M).trace =
        (M * Matrix.kronecker (1 : CMatrix a) T).trace := by
      rw [Matrix.trace_mul_comm]
    _ = ((partialTraceA (a := a) (b := b) M) * T).trace := by
      exact (partialTraceA_mul_trace_eq_trace_mul_kronecker_one_right
        (a := a) (b := b) M T).symm
    _ = (T * partialTraceA (a := a) (b := b) M).trace := by
      rw [Matrix.trace_mul_comm]

/-- Conjugate transpose commutes with partial trace on the second subsystem. -/
theorem partialTraceB_conjTranspose [Fintype b] (X : CMatrix (Prod a b)) :
    Matrix.conjTranspose (partialTraceB X) = partialTraceB (Matrix.conjTranspose X) := by
  ext i i'
  simp only [partialTraceB, Matrix.conjTranspose_apply, star_sum]

/-- `matrixScale 1` is the identity. -/
theorem matrixScale_one (M : CMatrix a) : matrixScale 1 M = M := by
  ext i j'; simp [matrixScale]

end
end QIT
end

/- QIT.Core.State -/
section
open scoped ComplexOrder MatrixOrder
namespace QIT
universe u v w
noncomputable section
namespace State
variable {a : Type u} {b : Type v} {c : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

theorem trace_re_eq_one (rho : State a) : rho.matrix.trace.re = 1 := by
  rw [rho.trace_eq_one]
  norm_num

omit [DecidableEq a] in
theorem posSemidef_trace_ne_zero_of_ne_zero
    {M : CMatrix a} (hM : M.PosSemidef) (hM_ne : M ≠ 0) :
    M.trace.re ≠ 0 := by
  intro htrace_re
  have htrace : M.trace = 0 := by
    apply Complex.ext
    · exact htrace_re
    · exact (Matrix.PosSemidef.trace_nonneg hM).2.symm
  exact hM_ne ((Matrix.PosSemidef.trace_eq_zero_iff hM).mp htrace)

/-- Normalize a positive semidefinite matrix with nonzero trace. -/
def normalizePSD (M : CMatrix a) (hM : M.PosSemidef) (htr_ne : M.trace.re ≠ 0) :
    State a where
  matrix := (M.trace.re)⁻¹ • M
  pos := Matrix.PosSemidef.smul hM (by
    have htr_pos : 0 < M.trace.re :=
      lt_of_le_of_ne (Matrix.PosSemidef.trace_nonneg hM).1 htr_ne.symm
    exact_mod_cast inv_nonneg.mpr htr_pos.le)
  trace_eq_one := by
    rw [Matrix.trace_smul]
    have htrace_im : M.trace.im = 0 := (Matrix.PosSemidef.trace_nonneg hM).2.symm
    apply Complex.ext
    · simp [Complex.real_smul, htr_ne]
    · simp [Complex.real_smul, htrace_im]

/-- The unique density state on the unit system. -/
def unit : State PUnit where
  matrix := 1
  pos := Matrix.PosSemidef.one
  trace_eq_one := by
    rw [Matrix.trace_one]
    norm_num

@[simp]
theorem reindex_refl (rho : State a) :
    rho.reindex (Equiv.refl a) = rho := by
  ext i j
  rfl

/-- `Tr_B (rho_A tensor sigma_B) = rho_A`. -/
theorem partialTraceB_prod (rho : State a) (sigma : State b) :
    partialTraceB (a := a) (b := b) (rho.prod sigma).matrix = rho.matrix := by
  rw [prod, partialTraceB_kronecker, sigma.trace_eq_one]
  ext i i'
  simp [matrixScale]

theorem marginalA_reindex_prodCongr {α : Type u} {β : Type v} {γ : Type w} {δ : Type _}
    [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype γ] [DecidableEq γ] [Fintype δ] [DecidableEq δ]
    (ρ : State (Prod α γ)) (e : α ≃ β) (f : γ ≃ δ) :
    (ρ.reindex (Equiv.prodCongr e f)).marginalA = ρ.marginalA.reindex e := by
  apply State.ext
  ext i j
  simp [State.marginalA, State.reindex, partialTraceB]
  apply Fintype.sum_equiv f.symm
  intro x
  rfl

variable [Fintype c] [DecidableEq c]

/-- IID tensor power of a density state. -/
def tensorPower (rho : State a) : (n : Nat) -> State (TensorPower a n)
  | 0 => unit
  | n + 1 => rho.prod (tensorPower rho n)

/-- The zeroth tensor power is the unit-system state. -/
theorem tensorPower_zero (rho : State a) :
    tensorPower rho 0 = unit := rfl

/-- Successor tensor powers unfold as a product with one more IID factor. -/
theorem tensorPower_succ (rho : State a) (n : Nat) :
    tensorPower rho (n + 1) = rho.prod (tensorPower rho n) := rfl

end State
end
end QIT
end

/- QIT.Classical.Ensemble -/
section
open scoped ComplexOrder MatrixOrder NNReal
namespace QIT
universe u v w
noncomputable section
variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a] [DecidableEq a]
namespace Ensemble
variable {E : Ensemble ι a}

/-- Ensemble probabilities are nonnegative when read as real numbers. -/
theorem prob_nonneg (E : Ensemble ι a) (i : ι) : 0 ≤ (E.probs i : ℝ) :=
  NNReal.coe_nonneg (E.probs i)

end Ensemble
end
end QIT
end

/- QIT.Core.Map -/
section
open scoped ComplexOrder MatrixOrder
namespace QIT
universe u v w x y
noncomputable section
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
namespace MatrixMap

/-- A Kraus map is trace-preserving when its Heisenberg adjoint is unital. -/
theorem ofKraus_isTracePreserving_of_krausAdjoint_one {κ : Type w} [Fintype κ]
    (K : κ → Matrix b a ℂ) (hK : krausAdjoint K (1 : CMatrix b) = 1) :
    IsTracePreserving (ofKraus K) := by
  intro X
  have hdual := ofKraus_trace_duality K X (1 : CMatrix b)
  rw [Matrix.mul_one] at hdual
  rw [hK, Matrix.mul_one] at hdual
  exact hdual

section KrausKadison
variable {κ : Type w} [Fintype κ] [DecidableEq κ]
end KrausKadison
variable {c : Type w}
variable [Fintype c] [DecidableEq c]

/-- Trace preservation is stable under composition of finite matrix maps. -/
theorem isTracePreserving_comp (Psi : MatrixMap b c) (Phi : MatrixMap a b)
    (hPsi : IsTracePreserving Psi) (hPhi : IsTracePreserving Phi) :
    IsTracePreserving (Psi.comp Phi) := by
  intro X
  exact (hPsi (Phi X)).trans (hPhi X)

variable {c : Type w} {d : Type x}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
end MatrixMap
end
end QIT
end

/- QIT.Core.Channel -/
section
open scoped ComplexOrder MatrixOrder
namespace QIT
universe u v w x y
noncomputable section
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
namespace Channel
variable {c : Type w}
variable [Fintype c] [DecidableEq c]

/-- Composition of finite-dimensional quantum channels. -/
def comp (Psi : Channel b c) (Phi : Channel a b) : Channel a c where
  map := Psi.map.comp Phi.map
  completelyPositive :=
    MatrixMap.isCompletelyPositive_comp Psi.map Phi.map
      Psi.completelyPositive Phi.completelyPositive
  tracePreserving :=
    MatrixMap.isTracePreserving_comp Psi.map Phi.map
      Psi.tracePreserving Phi.tracePreserving
  mapsPositive := by
    intro X hX
    exact Psi.mapsPositive (Phi.map X) (Phi.mapsPositive X hX)

/-- Applying a composed channel is the same as applying the two channels in
sequence. -/
theorem applyState_comp (Psi : Channel b c) (Phi : Channel a b) (rho : State a) :
    (Psi.comp Phi).applyState rho = Psi.applyState (Phi.applyState rho) := by
  apply State.ext
  rfl

/-- The preparation channel acts by reading the diagonal classical weights. -/
@[simp]
theorem prepare_map {x : Type w} [Fintype x] [DecidableEq x]
    (rho : x → State b) (X : CMatrix x) :
    (prepare rho).map X = ∑ x, X x x • (rho x).matrix := by
  show prepareMap rho X = _
  rfl

variable {c : Type w} {d : Type x}
variable [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
end Channel
namespace State
variable {c : Type w} [Fintype c] [DecidableEq c]
end State
namespace Channel
variable (Phi : Channel a b)
end Channel
end
end QIT
end

/- QIT.Classical.CQState -/
section
open scoped ComplexOrder MatrixOrder NNReal
namespace QIT
universe u v
noncomputable section
variable {ι : Type u} {a : Type v}
variable [Fintype ι] [Fintype a]
variable [DecidableEq ι] [DecidableEq a]
namespace Ensemble

/-- Tracing out the quantum system gives the classical distribution diag(p). -/
theorem partialTraceB_cqState (E : Ensemble ι a) :
    partialTraceB (E.cqState.matrix) = Matrix.diagonal (fun x => ((E.probs x : ℂ))) := by
  ext x x'
  simp only [cqState_matrix, partialTraceB, Matrix.sum_apply, Matrix.diagonal_apply,
    Matrix.smul_apply, Matrix.kronecker, Matrix.kroneckerMap_apply]
  by_cases h : x = x'
  · subst h
    rw [if_pos rfl]
    have key : ∀ (i : a),
        (∑ c : ι, (E.probs c • (Matrix.single c c (1 : ℂ) x x * (E.states c).matrix i i) : ℂ)) =
          (E.probs x • (E.states x).matrix i i : ℂ) := by
      intro i
      rw [Finset.sum_eq_single_of_mem x (Finset.mem_univ _)
          fun c _ hc => by
            have hz : Matrix.single c c (1 : ℂ) x x = 0 := by
              rw [Matrix.single_apply, if_neg fun hcc => hc hcc.1]
            rw [hz, zero_mul, smul_zero]]
      simp only [Matrix.single_apply, and_self_iff, if_true, one_mul]
    simp only [key]
    rw [← Finset.smul_sum]
    show (E.probs x) • ((E.states x).matrix.trace) = ↑↑(E.probs x)
    rw [(E.states x).trace_eq_one, Algebra.smul_def, mul_one]
    rfl
  · rw [if_neg h]
    refine Finset.sum_eq_zero fun i _ => ?_
    refine Finset.sum_eq_zero fun j _ => ?_
    have hz : Matrix.single j j (1 : ℂ) x x' = 0 := by
      rw [Matrix.single_apply, if_neg fun hcc => h (hcc.1.symm.trans hcc.2)]
    rw [hz, zero_mul, smul_zero]

end Ensemble
namespace Classical
variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
end Classical
end
end QIT
end

/- QIT.Core.POVMProbability -/
section
open scoped ComplexOrder MatrixOrder NNReal
namespace QIT
universe u v w
noncomputable section
namespace POVM
variable {y : Type u} {a : Type v}
variable [Fintype y] [DecidableEq y] [Fintype a] [DecidableEq a]
variable {b : Type w} [Fintype b] [DecidableEq b]

/-- The state obtained by embedding a system into a larger finite space through
an isometry. -/
def isometryLiftState (rho : State a) (V : Matrix b a ℂ)
    (_hV : Matrix.conjTranspose V * V = 1) : State b where
  matrix := V * rho.matrix * Matrix.conjTranspose V
  pos := rho.pos.mul_mul_conjTranspose_same V
  trace_eq_one := by
    calc
      (V * rho.matrix * Matrix.conjTranspose V).trace =
          ((Matrix.conjTranspose V * V) * rho.matrix).trace := by
            rw [Matrix.trace_mul_cycle]
      _ = rho.matrix.trace := by
            rw [_hV, Matrix.one_mul]
      _ = 1 := rho.trace_eq_one

end POVM
end
end QIT
end

/- QIT.Classical.Bridge -/
section
open scoped ComplexOrder MatrixOrder NNReal
namespace QIT
namespace Classical
universe u v
noncomputable section
variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]

/-- A classical probability distribution as a diagonal density state. -/
def diagonalState (p : ι → ℝ≥0) (hsum : ∑ i, p i = 1) : State ι where
  matrix := Matrix.diagonal fun i => (p i : ℂ)
  pos := by
    exact Matrix.PosSemidef.diagonal fun i => by
      simp
  trace_eq_one := by
    rw [Matrix.trace]
    simp only [Matrix.diag, Matrix.diagonal_apply_eq]
    simpa using congrArg (fun r : ℝ≥0 => (r : ℂ)) hsum

/-- The diagonal-state matrix is the diagonal matrix of probabilities. -/
@[simp]
theorem diagonalState_matrix (p : ι → ℝ≥0) (hsum : ∑ i, p i = 1) :
    (diagonalState p hsum).matrix = Matrix.diagonal fun i => (p i : ℂ) := by
  rfl

/-- The diagonal entry of a classical diagonal state is its probability. -/
@[simp]
theorem diagonalState_apply_self (p : ι → ℝ≥0) (hsum : ∑ i, p i = 1) (i : ι) :
    (diagonalState p hsum).matrix i i = (p i : ℂ) := by
  simp [diagonalState]

@[simp]
theorem basisState_matrix (x : ι) :
    (basisState x).matrix = Matrix.single x x (1 : ℂ) :=
  rfl

variable [Fintype a] [DecidableEq a]
variable {y : Type u}
variable [Fintype y] [DecidableEq y]
end
end Classical
end QIT
end

/- QIT.States.Purification.ReferenceIsometry -/
section
open scoped ComplexOrder MatrixOrder
namespace QIT
universe u v w
noncomputable section
namespace ReferenceIsometry
variable {r₁ : Type u} {r₂ : Type v} {a : Type w}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]
variable (V : ReferenceIsometry r₁ r₂)

/-- The basis embedding isometry induced by an injective finite map. -/
def ofInjective
    {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β] (f : α → β) (hf : Function.Injective f) :
    ReferenceIsometry α β where
  matrix := fun y x => if y = f x then 1 else 0
  isometry := by
    ext i j
    by_cases hij : i = j
    · subst j
      refine (Matrix.mul_apply ..).trans ?_
      rw [Finset.sum_eq_single (f i)]
      · show (starRingEnd ℂ) ((fun y x => if y = f x then (1:ℂ) else 0) (f i) i)
            * (fun y x => if y = f x then (1:ℂ) else 0) (f i) i
            = (1 : Matrix _ _ ℂ) i i
        simp
      · intro y _ hy
        show (starRingEnd ℂ) ((fun y x => if y = f x then (1:ℂ) else 0) y i)
            * (fun y x => if y = f x then (1:ℂ) else 0) y i = 0
        simp [hy]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ (f i)))
    · refine (Matrix.mul_apply ..).trans ?_
      rw [Finset.sum_eq_zero]
      · simp [hij]
      · intro y _
        by_cases hyi : y = f i
        · have hfi_ne_fj : f i ≠ f j := by
            intro h
            exact hij (hf h)
          show (starRingEnd ℂ) ((fun y x => if y = f x then (1:ℂ) else 0) y i)
              * (fun y x => if y = f x then (1:ℂ) else 0) y j = 0
          simp [hyi, hfi_ne_fj]
        · show (starRingEnd ℂ) ((fun y x => if y = f x then (1:ℂ) else 0) y i)
              * (fun y x => if y = f x then (1:ℂ) else 0) y j = 0
          simp [hyi]

variable {r₃ : Type w} [Fintype r₃] [DecidableEq r₃]
variable {r₃ : Type*} {r₄ : Type*}
variable [Fintype r₃] [DecidableEq r₃] [Fintype r₄] [DecidableEq r₄]
end ReferenceIsometry
end
end QIT
end

/- QIT.Channels.Diamond -/
section
open scoped ComplexOrder MatrixOrder
namespace QIT
universe u v w x
noncomputable section
namespace MatrixMap
variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r]
variable (a b)

/-- Matrix-map form of tracing out the second tensor factor. -/
def partialTraceB : MatrixMap (Prod a b) a where
  toFun X := QIT.partialTraceB (a := a) (b := b) X
  map_add' X Y := by
    ext i j
    simp [QIT.partialTraceB, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [QIT.partialTraceB, Finset.mul_sum]

variable {a b}

@[simp]
theorem partialTraceB_apply (X : CMatrix (Prod a b)) :
    partialTraceB a b X = QIT.partialTraceB (a := a) (b := b) X :=
  rfl

section BlockCompression
variable {ι : Type x} {β : Type w} [Fintype ι] [DecidableEq ι]
variable [Fintype β] [DecidableEq β]
end BlockCompression
section SumInrCompression
variable {α : Type u} [Fintype α] [DecidableEq α]
end SumInrCompression
section SumInrBlockCompression
variable {extra : Type u} {α : Type v}
variable [Fintype extra] [DecidableEq extra] [Fintype α] [DecidableEq α]
end SumInrBlockCompression
section SumInrTraceDiscard
variable {r : Type u} {α : Type v} {β : Type w}
variable [Fintype r] [DecidableEq r] [Fintype α] [DecidableEq α]
variable [Fintype β] [DecidableEq β]
end SumInrTraceDiscard
section ReferenceIsometryChannel
variable {r₁ : Type w} {r₂ : Type x}
variable [Fintype r₁] [DecidableEq r₁] [Fintype r₂] [DecidableEq r₂]

/-- The channel induced by an isometry on a finite reference system. -/
def ofReferenceIsometry (V : ReferenceIsometry r₁ r₂) : MatrixMap r₁ r₂ :=
  MatrixMap.ofKraus (fun _ : Unit => V.matrix)

@[simp]
theorem ofReferenceIsometry_apply (V : ReferenceIsometry r₁ r₂)
    (X : CMatrix r₁) :
    ofReferenceIsometry V X =
      V.matrix * X * Matrix.conjTranspose V.matrix := by
  simp [ofReferenceIsometry, MatrixMap.ofKraus]

theorem ofReferenceIsometry_ofInjective_single
    {α : Type u} {β : Type v} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    (f : α → β) (hf : Function.Injective f) (i j : α) :
    ofReferenceIsometry (ReferenceIsometry.ofInjective f hf)
      (Matrix.single i j (1 : ℂ)) =
      Matrix.single (f i) (f j) (1 : ℂ) := by
  ext y y'
  rw [ofReferenceIsometry_apply]
  have hleft (k : α) :
      ((ReferenceIsometry.ofInjective f hf).matrix * Matrix.single i j (1 : ℂ)) y k =
        if k = j then (if y = f i then 1 else 0) else 0 := by
    rw [Matrix.mul_apply]
    by_cases hkj : k = j
    · subst k
      rw [Finset.sum_eq_single i]
      · simp [ReferenceIsometry.ofInjective]
      · intro x _ hx
        have hix : i ≠ x := fun h => hx h.symm
        simp [hix]
      · intro hnot
        exact False.elim (hnot (Finset.mem_univ i))
    · rw [Finset.sum_eq_zero]
      · simp [hkj]
      · intro x _
        have hjk : j ≠ k := fun h => hkj h.symm
        simp [hjk]
  have hmat : ∀ (y : β) (x : α),
      (ReferenceIsometry.ofInjective f hf).matrix y x =
        if y = f x then (1 : ℂ) else 0 := fun _ _ => rfl
  rw [Matrix.mul_apply]
  simp_rw [hleft]
  by_cases hy' : y' = f j
  · rw [Finset.sum_eq_single j]
    · simp [hy', hmat, Matrix.conjTranspose_apply, Matrix.single_apply, eq_comm]
    · intro k _ hk
      simp [hk]
    · intro hnot
      exact False.elim (hnot (Finset.mem_univ j))
  · rw [Finset.sum_eq_zero]
    · simp [hy', eq_comm]
    · intro k _
      by_cases hkj : k = j
      · subst k
        simp [hy', hmat, Matrix.conjTranspose_apply]
      · simp [hkj]

theorem ofReferenceIsometry_isCompletelyPositive
    (V : ReferenceIsometry r₁ r₂) :
    IsCompletelyPositive (ofReferenceIsometry V) := by
  rw [ofReferenceIsometry, IsCompletelyPositive, choi_ofKraus]
  exact Matrix.posSemidef_sum Finset.univ (fun _ _ =>
    Matrix.posSemidef_vecMulVec_self_star
      (fun x : Prod r₁ r₂ => V.matrix x.2 x.1))

theorem ofReferenceIsometry_isTracePreserving
    (V : ReferenceIsometry r₁ r₂) :
    IsTracePreserving (ofReferenceIsometry V) := by
  intro X
  rw [ofReferenceIsometry_apply]
  exact V.trace_apply_block X

theorem kron_ofReferenceIsometry_idChannel_apply_eq_applyMatrixLeft
    (V : ReferenceIsometry r₁ r₂) (X : CMatrix (Prod r₁ a)) :
    MatrixMap.kron (ofReferenceIsometry V) (Channel.idChannel a).map X =
      V.applyMatrix X := by
  ext ra ra'
  rw [MatrixMap.kron_idChannel_apply_slice]
  change MatrixMap.ofReferenceIsometry V
      (ReferenceIsometry.targetBlock X ra.2 ra'.2) ra.1 ra'.1 =
    (V.matrix * ReferenceIsometry.targetBlock X ra.2 ra'.2 *
      Matrix.conjTranspose V.matrix) ra.1 ra'.1
  rw [MatrixMap.ofReferenceIsometry_apply]

end ReferenceIsometryChannel
variable {κ : Type x} [Fintype κ]

/-- Scalar-output effect functional `X ↦ Tr(XE)`.

The Kraus form uses `sqrt(E)` so complete positivity is immediate when `E` is
positive semidefinite.  This is the finite matrix-map form of the extraction
functional used in CKR `extractpart` [ChristandlKoenigRenner2008Postselection,
christandl-koenig-renner-2008-postselection.tex:319-357]. -/
def traceEffectToUnit (E : CMatrix a) : MatrixMap a PUnit :=
  MatrixMap.ofKraus (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i)

private theorem traceEffectToUnit_krausAdjoint_one_of_posSemidef
    {E : CMatrix a} (hE : E.PosSemidef) :
    krausAdjoint (a := a) (b := PUnit)
      (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i)
      (1 : CMatrix PUnit) = E := by
  let K : a → Matrix PUnit a ℂ := fun k => fun (_ : PUnit) (i : a) =>
    (psdSqrt E) k i
  let S : CMatrix a := psdSqrt E
  have hSsq : S * S = E := by
    simpa [S] using psdSqrt_mul_self_of_posSemidef hE
  have hS : S.IsHermitian := by
    simpa [S] using psdSqrt_isHermitian E
  ext i j
  calc
    krausAdjoint K (1 : CMatrix PUnit) i j =
        ∑ k : a, star (S k i) * S k j := by
          rw [krausAdjoint, Matrix.sum_apply]
          refine Finset.sum_congr rfl fun k _ => ?_
          refine Eq.trans (Matrix.mul_apply ..) ?_
          rw [Finset.sum_eq_single (PUnit.unit : PUnit)]
          · rw [Matrix.mul_one]
            rfl
          · intro x _ hx
            exact absurd (Subsingleton.elim x PUnit.unit) hx
          · intro hnot
            exact absurd (Finset.mem_univ PUnit.unit) hnot
    _ = ∑ k : a, S i k * S k j := by
          refine Finset.sum_congr rfl fun k _ => ?_
          have hstar : star (S k i) = S i k := by
            simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hS i) k
          simp [hstar]
    _ = (S * S) i j := by simp [Matrix.mul_apply]
    _ = E i j := by rw [hSsq]

theorem traceEffectToUnit_apply_of_posSemidef {E X : CMatrix a}
    (hE : E.PosSemidef) :
    traceEffectToUnit E X = fun _ _ : PUnit => (X * E).trace := by
  ext u v
  cases u
  cases v
  have hdual := ofKraus_trace_duality
    (a := a) (b := PUnit)
    (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i) X
    (1 : CMatrix PUnit)
  have hAdj := traceEffectToUnit_krausAdjoint_one_of_posSemidef (a := a) hE
  rw [traceEffectToUnit]
  have hleft :
      (((MatrixMap.ofKraus
          (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i)) X) *
          (1 : CMatrix PUnit)).trace =
        ((MatrixMap.ofKraus
          (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i)) X).trace := by
    rw [Matrix.mul_one]
  rw [hleft] at hdual
  rw [hAdj] at hdual
  simpa [Matrix.trace] using hdual

/-- Effect functionals are trace-nonincreasing CP when `0 ≤ E ≤ 1`. -/
theorem traceEffectToUnit_traceNonincreasingCP {E : CMatrix a}
    (hEpos : E.PosSemidef) (hEle : E ≤ 1) :
    TraceNonincreasingCP (traceEffectToUnit E) where
  completelyPositive := by
    rw [traceEffectToUnit, IsCompletelyPositive]
    refine Eq.mp (congrArg Matrix.PosSemidef (choi_ofKraus
      (fun k : a => fun (_ : PUnit) (i : a) => (psdSqrt E) k i))).symm ?_
    exact Matrix.posSemidef_sum Finset.univ fun k _ =>
      Matrix.posSemidef_vecMulVec_self_star _
  traceNonincreasing := by
    intro X hX
    have htr : (traceEffectToUnit E X).trace = (X * E).trace := by
      rw [traceEffectToUnit_apply_of_posSemidef hEpos]
      show (∑ _p : PUnit, (X * E).trace) = (X * E).trace
      simp
    rw [htr]
    have hcomp : (1 - E).PosSemidef := by
      rwa [← Matrix.le_iff]
    have hnonneg := cMatrix_trace_mul_posSemidef_re_nonneg hX hcomp
    have hcalc :
        ((X * (1 - E)).trace).re = X.trace.re - ((X * E).trace).re := by
      rw [Matrix.mul_sub, Matrix.trace_sub, Matrix.mul_one]
      simp
    have hle : ((X * E).trace).re ≤ X.trace.re := by
      linarith
    exact hle

end MatrixMap
namespace ReferenceIsometry
variable {α : Type u} {β : Type v}
variable [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

/-- The basis permutation isometry induced by a finite equivalence. -/
def ofEquiv (e : α ≃ β) : ReferenceIsometry α β where
  matrix := fun y x => if y = e x then 1 else 0
  isometry := (ofInjective e e.injective).isometry

end ReferenceIsometry
namespace Channel
variable {a : Type u} {b : Type v} {r : Type w}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
variable [Fintype r] [DecidableEq r]

/-- The channel induced by a finite reference isometry. -/
def ofReferenceIsometry (V : ReferenceIsometry a b) : Channel a b where
  map := MatrixMap.ofReferenceIsometry V
  completelyPositive := MatrixMap.ofReferenceIsometry_isCompletelyPositive V
  tracePreserving := MatrixMap.ofReferenceIsometry_isTracePreserving V
  mapsPositive :=
    MatrixMap.isCompletelyPositive_mapsPositive (MatrixMap.ofReferenceIsometry V)
      (MatrixMap.ofReferenceIsometry_isCompletelyPositive V)

/-- Relabel a finite channel system along a basis equivalence. -/
def reindex (e : a ≃ b) : Channel a b where
  map := MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv e)
  completelyPositive :=
    MatrixMap.ofReferenceIsometry_isCompletelyPositive (ReferenceIsometry.ofEquiv e)
  tracePreserving :=
    MatrixMap.ofReferenceIsometry_isTracePreserving (ReferenceIsometry.ofEquiv e)
  mapsPositive :=
    MatrixMap.isCompletelyPositive_mapsPositive
      (MatrixMap.ofReferenceIsometry (ReferenceIsometry.ofEquiv e))
      (MatrixMap.ofReferenceIsometry_isCompletelyPositive (ReferenceIsometry.ofEquiv e))

@[simp]
theorem reindex_applyState (e : a ≃ b) (ρ : State a) :
    (reindex e).applyState ρ = ρ.reindex e := by
  apply State.ext
  ext i j
  have hmap : ((Channel.reindex e).applyState ρ).matrix i j =
      ((ReferenceIsometry.ofEquiv e).matrix * ρ.matrix *
        Matrix.conjTranspose (ReferenceIsometry.ofEquiv e).matrix) i j :=
    congrFun (congrFun (MatrixMap.ofReferenceIsometry_apply
      (ReferenceIsometry.ofEquiv e) ρ.matrix) i) j
  refine hmap.trans ?_
  show (∑ y : a, (∑ x : a, (if i = e x then (1:ℂ) else 0) * ρ.matrix x y) *
      (starRingEnd ℂ) (if j = e y then 1 else 0)) =
    ρ.matrix (e.symm i) (e.symm j)
  rw [Finset.sum_eq_single (e.symm j)]
  · rw [Finset.sum_eq_single (e.symm i)]
    · simp
    · intro x _ hx
      have hne : i ≠ e x := by
        intro hi
        apply hx
        simp [hi]
      simp [hne]
    · simp
  · intro x _ hx
    have hne : j ≠ e x := by
      intro hj
      apply hx
      simp [hj]
    simp [hne]
  · simp

/-- Channel form of discarding a finite system and retaining only its trace. -/
def traceToUnit (a : Type u) [Fintype a] [DecidableEq a] :
    Channel a PUnit.{u + 1} where
  map := MatrixMap.traceEffectToUnit (1 : CMatrix a)
  completelyPositive :=
    (MatrixMap.traceEffectToUnit_traceNonincreasingCP
      (a := a) Matrix.PosSemidef.one le_rfl).completelyPositive
  tracePreserving := by
    intro X
    rw [MatrixMap.traceEffectToUnit_apply_of_posSemidef Matrix.PosSemidef.one]
    rw [Matrix.mul_one]
    change (∑ _ : PUnit.{u + 1}, X.trace) = X.trace
    simp
  mapsPositive := by
    intro X hX
    exact (MatrixMap.traceEffectToUnit_traceNonincreasingCP
      (a := a) Matrix.PosSemidef.one le_rfl).mapsPositive X hX

/-- A replacer channel discards the input and prepares a fixed output state. -/
def replacer (τ : State b) : Channel a b :=
  (Channel.prepare (fun _ : PUnit.{u + 1} => τ)).comp (traceToUnit a)

@[simp]
theorem replacer_map (τ : State b) (X : CMatrix a) :
    (replacer (a := a) τ).map X = X.trace • τ.matrix := by
  show (Channel.prepare (fun _ : PUnit.{u + 1} => τ)).map
      ((Channel.traceToUnit a).map X) = X.trace • τ.matrix
  have h2 : (Channel.traceToUnit a).map X =
      (fun _ _ : PUnit.{u + 1} => (X * (1 : CMatrix a)).trace) :=
    MatrixMap.traceEffectToUnit_apply_of_posSemidef Matrix.PosSemidef.one
  rw [h2, Channel.prepare_map (fun _ : PUnit.{u + 1} => τ)
    (fun _ _ : PUnit.{u + 1} => (X * (1 : CMatrix a)).trace)]
  simp

end Channel
end
namespace State
end State
end QIT
end

/- QIT.States.MaximallyMixed -/
section
open scoped ComplexOrder MatrixOrder Matrix.Norms.L2Operator
open Matrix
namespace QIT
universe u v
noncomputable section
namespace State
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The normalized maximally mixed state on a nonempty finite system. -/
def maximallyMixed (a : Type u) [Fintype a] [DecidableEq a] [Nonempty a] : State a where
  matrix := (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix a)
  pos := by
    have hscalar : (0 : ℂ) ≤ (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) := by
      exact_mod_cast inv_nonneg.mpr (Nat.cast_nonneg (Fintype.card a : ℕ))
    exact Matrix.PosSemidef.smul Matrix.PosSemidef.one hscalar
  trace_eq_one := by
    rw [Matrix.trace_smul, Matrix.trace_one]
    have hcard : (Fintype.card a : ℂ) ≠ 0 := by
      exact_mod_cast (Nat.cast_ne_zero.mpr Fintype.card_ne_zero)
    norm_num [hcard]

@[simp]
theorem maximallyMixed_matrix [Nonempty a] :
    (maximallyMixed a).matrix =
      (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ) • (1 : CMatrix a) :=
  rfl

end State
end
end QIT
end

/- QIT.Information.Entropy.Log2Lemmas -/
section
namespace QIT
noncomputable section

/-- `log₂ (1 / x) = -log₂ x`. -/
theorem log2_one_div (x : ℝ) : log2 (1 / x) = -log2 x := by
  unfold log2
  rw [one_div, Real.log_inv]
  ring

/-- `log₂` is monotone on the positive half-line. -/
theorem log2_mono_of_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    log2 x ≤ log2 y := by
  unfold log2
  exact div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
    (le_of_lt (Real.log_pos one_lt_two))

/-- `-log₂` is antitone on the positive half-line. -/
theorem neg_log2_antitone_of_pos {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    -log2 y ≤ -log2 x := by
  unfold log2
  exact neg_le_neg
    (div_le_div_of_nonneg_right (Real.log_le_log hx hxy)
      (le_of_lt (Real.log_pos one_lt_two)))

/-- `log₂ 2 = 1`. -/
theorem log2_two : log2 2 = 1 := by
  unfold log2
  have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  field_simp [hlog2]

/-- `log₂ 1 = 0`. -/
theorem log2_one : log2 1 = 0 := by
  unfold log2
  simp

/-- `x log₂ x = x · log₂ x`: the `0 log 0 := 0` convention agrees with the
pointwise product on all reals (since `log₂ 0 = 0`). -/
theorem xlog2_eq_mul_log2 (x : ℝ) : xlog2 x = x * log2 x := by
  by_cases hx : x = 0
  · simp [xlog2, hx]
  · simp [xlog2, hx]

end
end QIT
end

/- QIT.Information.Entropy.EntropyTensorPower -/
section
open scoped ComplexOrder MatrixOrder
open Matrix Polynomial
namespace QIT
universe u v
noncomputable section
variable {a : Type u} {b : Type v}
variable [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- The `n`-fold pairwise-product multiset `s^{⊗ n}`: each element is a product
of `n` elements drawn from `s`. -/
def tensorPowerMultiset (s : Multiset ℝ) : ℕ → Multiset ℝ
  | 0 => ({1} : Multiset ℝ)
  | n + 1 => s.bind fun x => (tensorPowerMultiset s n).map fun y => x * y

@[simp]
theorem tensorPowerMultiset_zero (s : Multiset ℝ) :
    tensorPowerMultiset s 0 = ({1} : Multiset ℝ) := rfl

@[simp]
theorem tensorPowerMultiset_succ (s : Multiset ℝ) (n : ℕ) :
    tensorPowerMultiset s (n + 1) =
      s.bind fun x => (tensorPowerMultiset s n).map fun y => x * y := rfl

namespace State

/-- Eigenvalues of an IID tensor-power density matrix: the spectrum of
`ρ.tensorPower n` is the `n`-fold pairwise-product multiset of the spectrum
of `ρ` [Wilde2011Qst, qit-notes.tex:1888-1920]. -/
theorem eigenvalueMultiset_tensorPower (ρ : State a) :
    (n : ℕ) →
      eigenvalueMultiset ((ρ.tensorPower n).pos.isHermitian) =
        tensorPowerMultiset (eigenvalueMultiset ρ.pos.isHermitian) n
  | 0 => by
      -- `ρ.tensorPower 0 = State.unit` on the unit system; its sole eigenvalue
      -- is `1`, matching `tensorPowerMultiset s 0 = {1}`.
      rw [State.tensorPower_zero, tensorPowerMultiset_zero]
      have hUnit : (State.unit.matrix : CMatrix PUnit).IsHermitian :=
        State.unit.pos.isHermitian
      -- The unit state's 1×1 identity matrix has trace 1; its single eigenvalue
      -- is therefore 1.
      have hTraceEq : (State.unit.matrix : CMatrix PUnit).trace =
          ∑ i : PUnit, (hUnit.eigenvalues i : ℂ) :=
        hUnit.trace_eq_sum_eigenvalues
      have hTraceOne : (State.unit.matrix : CMatrix PUnit).trace = 1 :=
        State.unit.trace_eq_one
      have hEig : hUnit.eigenvalues PUnit.unit = (1 : ℝ) := by
        have hSum : ∑ i : PUnit, (hUnit.eigenvalues i : ℂ) = 1 := by
          rw [← hTraceEq, hTraceOne]
        simpa using hSum
      show eigenvalueMultiset hUnit = ({1} : Multiset ℝ)
      rw [eigenvalueMultiset]
      simp [hEig]
  | n + 1 => by
      -- `ρ.tensorPower (n+1) = ρ.prod (ρ.tensorPower n)`; the product state's
      -- matrix is the Kronecker product, so apply the Kronecker spectrum lemma
      -- and the induction hypothesis.
      rw [State.tensorPower_succ, tensorPowerMultiset_succ]
      have hIH := eigenvalueMultiset_tensorPower ρ n
      -- The two sides share the same Kronecker matrix, so transport the
      -- `eigenvalueMultiset_kronecker` statement across the `State.prod` def.
      have hKron : eigenvalueMultiset
          (kronecker_isHermitian ρ.matrix (ρ.tensorPower n).matrix
            ρ.pos.isHermitian (ρ.tensorPower n).pos.isHermitian) =
          (eigenvalueMultiset ρ.pos.isHermitian).bind fun α =>
            (eigenvalueMultiset (ρ.tensorPower n).pos.isHermitian).map
              fun β => α * β :=
        eigenvalueMultiset_kronecker ρ.matrix (ρ.tensorPower n).matrix
          ρ.pos.isHermitian (ρ.tensorPower n).pos.isHermitian
      -- `(ρ.prod (ρ.tensorPower n))` unfolds to a Kronecker product; its
      -- `.pos.isHermitian` witness is definitionally the same matrix as
      -- `kronecker_isHermitian`, so `eigenvalueMultiset` agrees.
      show eigenvalueMultiset (kronecker_isHermitian ρ.matrix (ρ.tensorPower n).matrix
          ρ.pos.isHermitian (ρ.tensorPower n).pos.isHermitian) = _
      rw [hKron, hIH]

end State
namespace State

/-- **Diagonal-state entropy bridge.** If a state's matrix is the real
diagonal matrix `Matrix.diagonal (fun i => (p i : ℂ))`, then its von Neumann
entropy equals the Shannon entropy of the diagonal distribution:
`S(ρ) = -∑ i, xlog2 (p i)`.

The spectrum of a real diagonal matrix is its diagonal entries (with
multiplicity) via `eigenvalueMultiset_diagonal_ofReal`; `eigenvalueMultiset_eq_of_eq`
transports that statement across the propositional equality `ρ.matrix = …`,
and `vonNeumann_eq_neg_sum_eigenvalueMultiset` turns the entropy into a
multiset sum. This is the bridge used by the maximally-correlated and
classical-quantum mutual-information computations. -/
lemma vonNeumann_eq_neg_sum_xlog2_of_diagonal
    (ρ : State a) (p : a → ℝ)
    (hρ : ρ.matrix = Matrix.diagonal fun i => (p i : ℂ)) :
    vonNeumann ρ = -(∑ i, xlog2 (p i)) := by
  have hD : (Matrix.diagonal fun i => (p i : ℂ)).IsHermitian := hρ ▸ ρ.pos.isHermitian
  have hSpec : eigenvalueMultiset ρ.pos.isHermitian = Multiset.map p Finset.univ.val := by
    rw [eigenvalueMultiset_eq_of_eq hρ ρ.pos.isHermitian hD,
      eigenvalueMultiset_diagonal_ofReal p hD]
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset, hSpec]
  simp only [Multiset.map_map, Finset.sum_eq_multiset_sum]
  rfl

/-- `xlog2 x * Real.log 2 = x * Real.log x` for `0 ≤ x`. -/
private lemma xlog2_mul_log2_self {x : ℝ} (hx : 0 ≤ x) :
    xlog2 x * Real.log 2 = x * Real.log x := by
  by_cases hzx : x = 0
  · simp [xlog2, hzx, Real.log_zero]
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzx)
    simp only [xlog2, if_neg (ne_of_gt hxp), log2]
    field_simp

/-- For nonneg `x, y`, the entropy-split identity (each side times
`Real.log 2`):
`xlog2 (x * y) · log 2 = y · (xlog2 x · log 2) + x · (xlog2 y · log 2)`. -/
private lemma xlog2_mul_split {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    xlog2 (x * y) * Real.log 2 =
      y * (xlog2 x * Real.log 2) + x * (xlog2 y * Real.log 2) := by
  rw [xlog2_mul_log2_self (mul_nonneg hx hy), xlog2_mul_log2_self hx,
      xlog2_mul_log2_self hy]
  by_cases hzx : x = 0 <;> by_cases hzy : y = 0
  · simp [hzx, hzy, Real.log_zero]
  · simp only [hzx, zero_mul, Real.log_zero, mul_zero]; ring
  · simp only [hzy, mul_zero, Real.log_zero, mul_zero]; ring
  · have hxp : 0 < x := lt_of_le_of_ne hx (Ne.symm hzx)
    have hyp : 0 < y := lt_of_le_of_ne hy (Ne.symm hzy)
    rw [Real.log_mul (ne_of_gt hxp) (ne_of_gt hyp)]
    ring

/-- Inner sum: `∑_{y ∈ t} xlog2 (x * y) · log 2 =
x · (∑_t xlog2 · log 2) + (∑_t y) · (xlog2 x · log 2)`. -/
private lemma xlog2_sum_inner (t : Multiset ℝ) (x : ℝ)
    (hx : 0 ≤ x) (ht : ∀ y ∈ t, 0 ≤ y) :
    (t.map (fun y => xlog2 (x * y))).sum * Real.log 2 =
      x * ((t.map xlog2).sum * Real.log 2) +
        t.sum * (xlog2 x * Real.log 2) := by
  -- (1) Pull the `· Real.log 2` inside the sum.
  rw [← multiset_sum_mul_const]
  -- (2) Per-element congruence via the product-split identity.
  rw [Multiset.map_congr rfl (fun y hy => xlog2_mul_split hx (ht y hy))]
  -- (3) Distribute over `+`, then factor each summand by a constant.
  rw [multiset_sum_add_distrib]
  · -- First summand: Σ_y y * (xlog2 x * log 2) = (Σ_y y) * (xlog2 x * log 2)
    rw [multiset_sum_mul_const, Multiset.map_id']
    -- Second summand: reorder x * (xlog2 y * log 2) into xlog2 y * (x * log 2),
    -- then factor out (x * log 2) via `multiset_sum_mul_const`.
    rw [Multiset.map_congr rfl (fun y _ =>
        (by ring : x * (xlog2 y * Real.log 2) = xlog2 y * (x * Real.log 2)))]
    rw [multiset_sum_mul_const]
    ring

/-- The classical-register marginal of a cq state has Shannon entropy:
`S(ω_X) = -Σ_x xlog₂ p_x` (the base-2 Shannon entropy of the ensemble's
distribution). -/
theorem cqState_marginalA_vonNeumann {ι : Type v}
    [Fintype ι] [DecidableEq ι] (E : Ensemble ι a) :
    State.vonNeumann E.cqState.marginalA = -(∑ x, xlog2 ((E.probs x : ℝ))) := by
  have hρ : E.cqState.marginalA.matrix =
      Matrix.diagonal fun x => ((E.probs x : ℝ) : ℂ) := by
    rw [State.marginalA_matrix, Ensemble.partialTraceB_cqState]
  rw [State.vonNeumann_eq_neg_sum_xlog2_of_diagonal E.cqState.marginalA
      (fun x => (E.probs x : ℝ)) hρ]

/-- Sum of `xlog2 (x * y)` over a Kronecker-pair multiset equals
`(sum t) · (∑_s xlog2 · log 2) + (sum s) · (∑_t xlog2 · log 2)`,
i.e. each side scaled by `Real.log 2`. This is the single-step recursion
driving entropy additivity; it is the only place `Real.log_mul` enters. -/
private lemma xlog2_sum_kroneckerBind_mul_log2 (s t : Multiset ℝ)
    (hs : ∀ x ∈ s, 0 ≤ x) (ht : ∀ y ∈ t, 0 ≤ y) :
    (Multiset.map xlog2 (s.bind fun x => t.map fun y => x * y)).sum * Real.log 2 =
      t.sum * ((s.map xlog2).sum * Real.log 2) +
        s.sum * ((t.map xlog2).sum * Real.log 2) := by
  -- Expand the outer map over the bind, then sum the inner maps via
  -- `multiset_sum_bind`, then pull `· Real.log 2` inside the outer sum so the
  -- per-element `xlog2_sum_inner` identity applies directly.
  rw [Multiset.map_bind, multiset_sum_bind, ← multiset_sum_mul_const]
  rw [Multiset.map_congr rfl (fun x hx =>
      Eq.trans
        (congrArg (fun m => m.sum * Real.log 2)
          (Multiset.map_map xlog2 (fun y => x * y) t))
        (xlog2_sum_inner t x (hs x hx) ht))]
  rw [multiset_sum_add_distrib]
  · -- First summand: Σ_x x * ((t.map xlog2).sum * log 2) = (s.sum) * (...).
    rw [multiset_sum_mul_const, Multiset.map_id']
    -- Second summand: reorder t.sum * (xlog2 x * log 2) into xlog2 x * (t.sum * log 2),
    -- then factor out (t.sum * log 2) via `multiset_sum_mul_const`.
    rw [Multiset.map_congr rfl (fun x _ =>
        (by ring : t.sum * (xlog2 x * Real.log 2) = xlog2 x * (t.sum * Real.log 2)))]
    rw [multiset_sum_mul_const]
    ring

/-- The n-fold pairwise-product multiset of a density state's spectrum sums
to 1 (trace-1 normalization, `Σ λ = 1`, raised to the `n`-th Kronecker
power). -/
lemma tensorPowerMultiset_sum (ρ : State a) (n : ℕ) :
    (tensorPowerMultiset (eigenvalueMultiset ρ.pos.isHermitian) n).sum = 1 := by
  induction n with
  | zero => simp [tensorPowerMultiset_zero]
  | succ k ih =>
    rw [tensorPowerMultiset_succ, multiset_sum_bind]
    -- Inner sum: Σ_y (x * y) = x * (Σ_y y).
    have hInner : ∀ x, ((tensorPowerMultiset (eigenvalueMultiset ρ.pos.isHermitian) k).map
        (fun y => x * y)).sum =
        x * (tensorPowerMultiset (eigenvalueMultiset ρ.pos.isHermitian) k).sum := by
      intro x
      rw [Multiset.map_congr rfl (fun y _ =>
            (by ring : x * y = y * x)), multiset_sum_mul_const, Multiset.map_id']
      ring
    rw [Multiset.map_congr rfl (fun x _ => hInner x)]
    rw [multiset_sum_mul_const, Multiset.map_id', ih, eigenvalueMultiset_sum]
    ring

/-- All entries of the tensor-power spectrum multiset are nonneg. -/
lemma tensorPowerMultiset_nonneg (ρ : State a) (n : ℕ) :
    ∀ z ∈ tensorPowerMultiset (eigenvalueMultiset ρ.pos.isHermitian) n, 0 ≤ z := by
  induction n with
  | zero =>
    simp only [tensorPowerMultiset_zero, Multiset.mem_singleton, forall_eq]
    norm_num
  | succ k ih =>
    intro z hz
    rw [tensorPowerMultiset_succ] at hz
    simp only [Multiset.mem_bind, Multiset.mem_map] at hz
    obtain ⟨x, hx, y, hy, rfl⟩ := hz
    exact mul_nonneg (eigenvalueMultiset_nonneg ρ x hx) (ih y hy)

/-- Sum of `xlog2` over the tensor-power spectrum, scaled by `Real.log 2`,
equals `n · (∑_s xlog2 · Real.log 2)`. This is the workhorse; the factor
`Real.log 2` is removed in `vonNeumann_tensorPower`. -/
private lemma xlog2_sum_tensorPower_mul_log2 (ρ : State a) (n : ℕ) :
    (Multiset.map xlog2
        (tensorPowerMultiset (eigenvalueMultiset ρ.pos.isHermitian) n)).sum
      * Real.log 2 =
      n * ((eigenvalueMultiset ρ.pos.isHermitian).map xlog2).sum * Real.log 2 := by
  induction n with
  | zero =>
    -- `tensorPowerMultiset s 0 = {1}`; `xlog2 1 * log 2 = 1 * log 1 = 0`.
    rw [tensorPowerMultiset_zero]
    simp only [Multiset.map_singleton, Multiset.sum_singleton,
      xlog2_mul_log2_self zero_le_one, Real.log_one, Nat.cast_zero, zero_mul, mul_zero]
  | succ k ih =>
    -- `tensorPowerMultiset s (k+1) = s.bind (· * ·) on tensorPowerMultiset s k`.
    rw [tensorPowerMultiset_succ]
    -- Apply the Kronecker-pair identity with outer = base spectrum,
    -- inner = `tensorPowerMultiset s k`.
    rw [xlog2_sum_kroneckerBind_mul_log2
        (eigenvalueMultiset ρ.pos.isHermitian)
        (tensorPowerMultiset (eigenvalueMultiset ρ.pos.isHermitian) k)
        (eigenvalueMultiset_nonneg ρ)
        (tensorPowerMultiset_nonneg ρ k)]
    -- Substitute the trace-1 sums (`s.sum = 1`, `t.sum = 1`) and the IH.
    rw [tensorPowerMultiset_sum, eigenvalueMultiset_sum, ih]
    push_cast; ring

/-- Von Neumann entropy is `n`-additive under the IID tensor power:
`S(ρ^{⊗ n}) = n · S(ρ)` [Wilde2011Qst, qit-notes.tex:1888-1920].

The proof rewrites the entropy as a multiset sum over the spectrum of
`ρ.tensorPower n`, applies the Kronecker-spectrum theorem (`Task 1`) to
swap in the n-fold pairwise-product multiset, then expands
`xlog2(∏ λⱼ) · log 2 = Σⱼ λⱼ·(log λⱼ)·log 2` via `Real.log_mul` (the
`0 log 0 := 0` convention absorbs zero eigenvalues). Each single-system
eigenvalue then appears in `|spec(ρ)|^{n-1}` tuples and the trace-1
normalization `Σ λ = 1` collapses the cross-terms, leaving `n · S(ρ)`. -/
theorem vonNeumann_tensorPower (ρ : State a) (n : ℕ) :
    vonNeumann (ρ.tensorPower n) = n * vonNeumann ρ := by
  -- Reduce both entropies to multiset sums over their spectra.
  rw [vonNeumann_eq_neg_sum_eigenvalueMultiset,
      vonNeumann_eq_neg_sum_eigenvalueMultiset]
  -- Swap the spectrum of `ρ.tensorPower n` for the tensor-power multiset.
  rw [eigenvalueMultiset_tensorPower ρ n]
  -- The workhorse identity, scaled by `Real.log 2 ≠ 0`; divide it out.
  have hLog2 : Real.log 2 ≠ 0 := (Real.log_pos one_lt_two).ne'
  have hScale := xlog2_sum_tensorPower_mul_log2 ρ n
  -- `(T.map xlog2).sum * log2 = n * (s.map xlog2).sum * log2`
  -- with `log2 ≠ 0` gives `(T.map xlog2).sum = n * (s.map xlog2).sum`.
  have hEq : ((tensorPowerMultiset (eigenvalueMultiset ρ.pos.isHermitian) n).map xlog2).sum =
      n * ((eigenvalueMultiset ρ.pos.isHermitian).map xlog2).sum :=
    mul_right_cancel₀ hLog2 hScale
  rw [hEq]
  ring

end State

/-- Top-level alias for the classical-register entropy of a cq state. -/
theorem cqState_marginalA_vonNeumann {ι : Type v}
    [Fintype ι] [DecidableEq ι] (E : Ensemble ι a) :
    State.vonNeumann E.cqState.marginalA = -(∑ x, xlog2 ((E.probs x : ℝ))) :=
  State.cqState_marginalA_vonNeumann E

end
end QIT
end

/- QIT.States.Geometry.FidelityConcavity -/
section
open scoped ComplexOrder MatrixOrder NNReal
open Matrix
namespace QIT
universe u
noncomputable section
namespace State
variable {a : Type u} [Fintype a] [DecidableEq a]

/-- A binary convex combination of normalized finite-dimensional states. -/
def convexCombination (t : ℝ) (ρ σ : State a) (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : State a where
  matrix := ((t : ℂ) • ρ.matrix) + (((1 - t : ℝ) : ℂ) • σ.matrix)
  pos := by
    exact Matrix.PosSemidef.add
      (ρ.pos.smul (by exact_mod_cast ht0))
      (σ.pos.smul (by exact_mod_cast sub_nonneg.mpr ht1))
  trace_eq_one := by
    rw [Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
      ρ.trace_eq_one, σ.trace_eq_one]
    simp

end State
end
end QIT
end

/- QIT.Information.Entropy.ConditionalEntropyConcavity -/
section
open scoped ComplexOrder MatrixOrder NNReal
namespace QIT
universe u v w
noncomputable section
namespace Ensemble
variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]

omit [DecidableEq ι] in
@[simp]
theorem marginalBipartiteB_probs (E : Ensemble ι (Prod a b)) :
    E.marginalBipartiteB.probs = E.probs := rfl

omit [DecidableEq ι] in
@[simp]
theorem marginalBipartiteB_states (E : Ensemble ι (Prod a b)) (x : ι) :
    E.marginalBipartiteB.states x = (E.states x).marginalB := rfl

end Ensemble
namespace State
variable {ι : Type u} {a : Type v} {b : Type w}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]
variable [Fintype b] [DecidableEq b]

private theorem mutualInformation_nonneg_forEntropyConcavity (ρ : State (Prod a b)) :
    0 ≤ QIT.mutualInformation ρ := by
  have hDPI :=
    QIT.mutualInformation_dataProcessing_local_channels_ge ρ
      (terminalMeasureChannel a) (terminalMeasureChannel b)
  have hzero :
      QIT.mutualInformation
          (((terminalMeasureChannel a).prod (terminalMeasureChannel b)).applyState ρ) = 0 :=
    mutualInformation_punit_punit_eq_zero _
  linarith

end State
namespace Ensemble
variable {ι : Type u} {a : Type v}
variable [Fintype ι] [DecidableEq ι]
variable [Fintype a] [DecidableEq a]

/-- Von Neumann entropy is concave on finite ensembles of states. -/
theorem vonNeumann_average_ge_sum (E : Ensemble ι a) :
    (∑ x, (E.probs x : ℝ) * (E.states x).vonNeumann) ≤
      E.averageState.vonNeumann := by
  have hI : 0 ≤ QIT.mutualInformation E.cqState :=
    State.mutualInformation_nonneg_forEntropyConcavity (ρ := E.cqState)
  rw [QIT.mutualInformation] at hI
  rw [cqState_marginalA_vonNeumann E] at hI
  rw [Ensemble.cqState_marginalB_eq_averageState E] at hI
  rw [cqState_vonNeumann E] at hI
  linarith

/-- Holevo information is bounded by the input alphabet size: χ(E)=I(X;B) ≤ H(X) ≤ log2|ι|. -/
theorem holevo_le_log_card_input (E : Ensemble ι a) :
    E.holevoInformation ≤ log2 (Fintype.card ι) := by
  calc E.holevoInformation
      = State.vonNeumann E.averageState
          - ∑ i, (E.probs i).toReal * State.vonNeumann (E.states i) := rfl
    _ ≤ -(∑ x, xlog2 ((E.probs x : ℝ))) := by
        linarith [vonNeumann_average_le_shannon_add_sum E]
    _ = State.vonNeumann E.cqState.marginalA := (cqState_marginalA_vonNeumann E).symm
    _ ≤ log2 (Fintype.card ι) := State.vonNeumann_le_log_card E.cqState.marginalA

end Ensemble
end
end QIT
end

/- QIT.Information.Entropy.MaximallyMixed -/
section
open scoped ComplexOrder MatrixOrder
open Matrix
namespace QIT
universe u
noncomputable section
namespace State
variable {a : Type u} [Fintype a] [DecidableEq a]

theorem vonNeumann_maximallyMixed [Nonempty a] :
    (maximallyMixed a).vonNeumann = log2 (Fintype.card a : ℝ) := by
  have hdiag :
      (maximallyMixed a).matrix =
        Matrix.diagonal (fun _ : a => (((Fintype.card a : ℝ)⁻¹ : ℝ) : ℂ)) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp [maximallyMixed]
    · simp [maximallyMixed, hij]
  rw [State.vonNeumann_eq_neg_sum_xlog2_of_diagonal _ _ hdiag]
  have hcard_pos : 0 < (Fintype.card a : ℝ) := by
    exact_mod_cast Fintype.card_pos_iff.mpr inferInstance
  have hcard_ne : (Fintype.card a : ℝ) ≠ 0 := ne_of_gt hcard_pos
  rw [Finset.sum_const, nsmul_eq_mul]
  simp only [xlog2, if_neg (inv_ne_zero hcard_ne), Finset.card_univ]
  unfold log2
  rw [Real.log_inv]
  field_simp [hcard_ne]

end State
end
end QIT
end


