-- Prove2me | Definitions.hex_65.hex_15.Def_NCTBatch024
-- name    : NCTBatch024
-- status  : Definition
-- author  : @JWang226
-- created : 2026-12-14T07:02:50.008686+00:00
-- url     : https://prove2.me/theorems/6515d318-d574-564f-947e-eb3c7ce2cc26
-- title:
--   States, operator bounds, and dilations of quantum measurements
-- statement:
--   A state on a represented operator algebra supplies quadratic forms and state-dependent distances. Block operator matrices describe extensions of the Hilbert space. The dilation formulas allow a measurement to be replaced by projections on an extension while preserving the probabilities observed in the fixed state.
-- source:
--   Thomas Vidick, MIPRE-formalization (Apache-2.0), adapted for Lean 4.33.1. https://github.com/vidick/MIPRE-formalization/blob/5926bdff5db621f44682a101007ef2fe3ae8d970/MIPRE/Foundations/OpBound.lean
--   Companion modules in the same revision include MIPRE.Foundations.OpCalculus, MIPRE.Foundations.Distances, MIPRE.Foundations.Sign, MIPRE.Foundations.OperatorMatrix, MIPRE.Foundations.BlockOrder.

import Mathlib.Analysis.CStarAlgebra.Basic
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.StarOrder
import Mathlib.Data.ZMod.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Tactic.IntervalCases
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Positive
import Mathlib.LinearAlgebra.Matrix.ConjTranspose
import Mathlib.Algebra.Order.Star.Basic
import Mathlib.Algebra.Star.Subalgebra
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.CStarAlgebra.Matrix
import Definitions.hex_94.hex_aa.Def_NCTSof01

/- MIPRE.Foundations.OpCalculus -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The state calculus on a Hilbert space

The estimates of the rigidity arguments are chains of bounds `‖T ψ‖ ≤ …` for operators `T` in
front of a fixed state `ψ`. This file is that calculus for bounded operators on any complex
inner product space:

* `Op.snorm ψ T = ‖T ψ‖`, with the triangle inequality, scalars, a bound in front and an
  isometry in front;
* `Op.Bnd T K`, the bound `‖T v‖ ≤ K ‖v‖` for every `v`, closed under sums, products and
  scalars;
* `Op.qform ψ T = Re ⟨ψ, T ψ⟩`, additive in `T`, with `‖T ψ‖² = qform ψ (T* T)`.

It is the first piece of the operator calculus of Phase 1(b) of `planning/mipco-track.md`,
which restates the matrix calculus over `H →L[ℂ] H` so that the stage analyses can be read in
any model with two commuting families of measurements. The matrix calculus of
`MIPRE/Foundations/OpBound.lean` is its instance on `EuclideanSpace ℂ N` through
`Matrix.toEuclideanCLM`, and its lemmas are proved from these.

As in the matrix calculus, the bound is a relation rather than the operator norm, and nothing
here uses the Loewner order on operators: the estimates need neither.
-/

namespace MIPRE

namespace Op

open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]

/-! ## The bound -/

/-- `‖T v‖ ≤ K ‖v‖` for every `v`: the operator norm of `T` is at most `K`, as a relation. -/
def Bnd (T : H →L[ℂ] H) (K : ℝ) : Prop := ∀ v, ‖T v‖ ≤ K * ‖v‖

theorem Bnd.add {T T' : H →L[ℂ] H} {K L : ℝ} (h : Bnd T K) (h' : Bnd T' L) :
    Bnd (T + T') (K + L) := fun v => by
  show ‖T v + T' v‖ ≤ (K + L) * ‖v‖
  rw [add_mul]
  exact le_trans (norm_add_le _ _) (add_le_add (h v) (h' v))

theorem Bnd.sub {T T' : H →L[ℂ] H} {K L : ℝ} (h : Bnd T K) (h' : Bnd T' L) :
    Bnd (T - T') (K + L) := fun v => by
  show ‖T v - T' v‖ ≤ (K + L) * ‖v‖
  rw [add_mul]
  exact le_trans (norm_sub_le _ _) (add_le_add (h v) (h' v))

theorem Bnd.mul {T T' : H →L[ℂ] H} {K L : ℝ} (hK : 0 ≤ K) (h : Bnd T K) (h' : Bnd T' L) :
    Bnd (T * T') (K * L) := fun v => by
  show ‖T (T' v)‖ ≤ K * L * ‖v‖
  rw [mul_assoc]
  exact le_trans (h (T' v)) (mul_le_mul_of_nonneg_left (h' v) hK)

/-- An operator of norm at most `K` is bounded by `K`. -/
theorem bnd_of_norm_le {T : H →L[ℂ] H} {K : ℝ} (h : ‖T‖ ≤ K) : Bnd T K := fun v =>
  le_trans (T.le_opNorm v) (mul_le_mul_of_nonneg_right h (norm_nonneg v))

/-! ## The norm on a fixed state -/

section SNorm

variable (ψ : H)

/-- `‖T ψ‖`, for a fixed state `ψ`. -/
def snorm (T : H →L[ℂ] H) : ℝ := ‖T ψ‖

theorem snorm_nonneg (T : H →L[ℂ] H) : 0 ≤ snorm ψ T := norm_nonneg _

theorem snorm_add_le (T T' : H →L[ℂ] H) : snorm ψ (T + T') ≤ snorm ψ T + snorm ψ T' :=
  norm_add_le (T ψ) (T' ψ)

theorem snorm_sub_le (T T' : H →L[ℂ] H) : snorm ψ (T - T') ≤ snorm ψ T + snorm ψ T' :=
  norm_sub_le (T ψ) (T' ψ)

theorem snorm_sub_comm (T T' : H →L[ℂ] H) : snorm ψ (T - T') = snorm ψ (T' - T) :=
  norm_sub_rev (T ψ) (T' ψ)

theorem snorm_smul (c : ℂ) (T : H →L[ℂ] H) : snorm ψ (c • T) = ‖c‖ * snorm ψ T :=
  norm_smul c (T ψ)

theorem snorm_one (hψ : ‖ψ‖ = 1) : snorm ψ (1 : H →L[ℂ] H) = 1 := hψ

/-- A bound in front of anything. -/
theorem snorm_mul_le {T : H →L[ℂ] H} {K : ℝ} (h : Bnd T K) (T' : H →L[ℂ] H) :
    snorm ψ (T * T') ≤ K * snorm ψ T' :=
  h (T' ψ)

/-- The triangle inequality over a finite sum. -/
theorem snorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) :
    snorm ψ (∑ i ∈ s, f i) ≤ ∑ i ∈ s, snorm ψ (f i) := by
  unfold snorm
  rw [_root_.sum_apply]
  exact norm_sum_le _ _

end SNorm

/-! ## The quadratic form -/

section QForm

variable (ψ : H)

/-- `Re ⟨ψ, T ψ⟩`. -/
noncomputable def qform (T : H →L[ℂ] H) : ℝ := (⟪ψ, T ψ⟫_ℂ).re

theorem qform_add (T T' : H →L[ℂ] H) : qform ψ (T + T') = qform ψ T + qform ψ T' := by
  show (⟪ψ, T ψ + T' ψ⟫_ℂ).re = _
  rw [inner_add_right, Complex.add_re]
  rfl

theorem qform_sub (T T' : H →L[ℂ] H) : qform ψ (T - T') = qform ψ T - qform ψ T' := by
  show (⟪ψ, T ψ - T' ψ⟫_ℂ).re = _
  rw [inner_sub_right, Complex.sub_re]
  rfl

theorem qform_smul_real (r : ℝ) (T : H →L[ℂ] H) : qform ψ ((r : ℂ) • T) = r * qform ψ T := by
  show (⟪ψ, (r : ℂ) • T ψ⟫_ℂ).re = _
  rw [inner_smul_right, Complex.re_ofReal_mul]
  rfl

theorem qform_zero : qform ψ (0 : H →L[ℂ] H) = 0 := by
  show (⟪ψ, (0 : H)⟫_ℂ).re = 0
  rw [inner_zero_right, Complex.zero_re]

theorem qform_sum {ι : Type*} (s : Finset ι) (f : ι → H →L[ℂ] H) :
    qform ψ (∑ i ∈ s, f i) = ∑ i ∈ s, qform ψ (f i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, qform_zero]
  | insert i s hi ih => rw [Finset.sum_insert hi, qform_add, ih, Finset.sum_insert hi]

theorem qform_one (hψ : ‖ψ‖ = 1) : qform ψ (1 : H →L[ℂ] H) = 1 := by
  show (⟪ψ, ψ⟫_ℂ).re = 1
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq, hψ, one_pow]

/-- `Re ⟨ψ, ψ⟩ = ‖ψ‖²`. -/
theorem qform_one_eq : qform ψ (1 : H →L[ℂ] H) = ‖ψ‖ ^ 2 := by
  show (⟪ψ, ψ⟫_ℂ).re = _
  rw [← RCLike.re_to_complex, inner_self_eq_norm_sq]

/-- **The quadratic form of a positive operator is nonnegative.** -/
theorem qform_nonneg_of_nonneg [CompleteSpace H] {T : H →L[ℂ] H} (h : 0 ≤ T) :
    0 ≤ qform ψ T := by
  have := ((ContinuousLinearMap.nonneg_iff_isPositive T).1 h).re_inner_nonneg_right ψ
  unfold qform
  rwa [← RCLike.re_to_complex]

/-- **The quadratic form is monotone.** -/
theorem qform_mono [CompleteSpace H] {T T' : H →L[ℂ] H} (h : T ≤ T') :
    qform ψ T ≤ qform ψ T' := by
  have h0 := qform_nonneg_of_nonneg ψ (sub_nonneg.2 h)
  rw [qform_sub] at h0
  linarith

end QForm

/-! ## Isometries and adjoints -/

section Adjoint

variable [CompleteSpace H] (ψ : H)

/-- **An isometry preserves the norm.** -/
theorem norm_apply_of_isometry {T : H →L[ℂ] H} (h : star T * T = 1) (v : H) : ‖T v‖ = ‖v‖ :=
  (ContinuousLinearMap.norm_map_iff_adjoint_comp_self T).2
    (by rw [← ContinuousLinearMap.star_eq_adjoint]; exact h) v

theorem bnd_one_of_isometry {T : H →L[ℂ] H} (h : star T * T = 1) : Bnd T 1 := fun v => by
  rw [norm_apply_of_isometry h, one_mul]

/-- **An orthogonal projection is bounded by one.** -/
theorem bnd_one_of_isStarProjection {P : H →L[ℂ] H} (hP : IsStarProjection P) : Bnd P 1 :=
  bnd_of_norm_le hP.norm_le

/-- **An operator with `T* T ≤ 1` is bounded by one**: `‖T v‖² = Re ⟨v, T* T v⟩ ≤ ‖v‖²`. -/
theorem bnd_one_of_star_mul_self_le {T : H →L[ℂ] H} (h : star T * T ≤ 1) : Bnd T 1 := by
  intro v
  have hpos : (1 - star T * T).IsPositive := (ContinuousLinearMap.le_def _ _).1 h
  have h1 := hpos.re_inner_nonneg_right v
  have hsq : ‖T v‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    have e : (⟪v, (1 - star T * T) v⟫_ℂ) = ⟪v, v⟫_ℂ - ⟪T v, T v⟫_ℂ := by
      show ⟪v, v - (star T) (T v)⟫_ℂ = _
      rw [inner_sub_right, ContinuousLinearMap.star_eq_adjoint,
        ContinuousLinearMap.adjoint_inner_right]
    rw [e, map_sub, inner_self_eq_norm_sq, inner_self_eq_norm_sq] at h1
    linarith
  rw [one_mul]
  nlinarith [norm_nonneg (T v), norm_nonneg v]

/-- An isometry in front changes nothing. -/
theorem snorm_mul_of_isometry {T : H →L[ℂ] H} (h : star T * T = 1) (T' : H →L[ℂ] H) :
    snorm ψ (T * T') = snorm ψ T' :=
  norm_apply_of_isometry h (T' ψ)

/-- **Replacing an operator by an isometry it is close to, in front of anything.** If `W` and
the isometry `WD` agree on the state to within `δ`, and `WD` commutes with `Z`, then `Z W` is
within `K δ` of `Z`, where `K` bounds `Z`. -/
theorem snorm_mul_swap {W WD Z : H →L[ℂ] H} {δ K : ℝ} (hWD : star WD * WD = 1)
    (hcomm : WD * Z = Z * WD) (hZ : Bnd Z K) (hK : 0 ≤ K) (hd : snorm ψ (W - WD) ≤ δ) :
    snorm ψ (Z * W) ≤ snorm ψ Z + K * δ := by
  have hsplit : Z * W = Z * (W - WD) + WD * Z := by
    rw [hcomm]
    noncomm_ring
  calc snorm ψ (Z * W) ≤ snorm ψ (Z * (W - WD)) + snorm ψ (WD * Z) := by
        rw [hsplit]; exact snorm_add_le ψ _ _
    _ ≤ K * δ + snorm ψ Z := by
        refine add_le_add ?_ (le_of_eq (snorm_mul_of_isometry ψ hWD Z))
        exact le_trans (snorm_mul_le ψ hZ _) (mul_le_mul_of_nonneg_left hd hK)
    _ = snorm ψ Z + K * δ := by ring

/-- **The squared state norm is the quadratic form of `T* T`.** -/
theorem snorm_sq_eq_qform (T : H →L[ℂ] H) : snorm ψ T ^ 2 = qform ψ (star T * T) := by
  show ‖T ψ‖ ^ 2 = (⟪ψ, (star T) (T ψ)⟫_ℂ).re
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_right,
    ← RCLike.re_to_complex, inner_self_eq_norm_sq]

end Adjoint

end Op

end MIPRE

end

/- MIPRE.Foundations.Distances -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/


section

/-!
# Distance measures

This file contains the definitions of the blueprint subsection "Distance measures"
(Section 2, "Foundations"): the dimension-normalized Hilbert--Schmidt inner product and
squared norm on complex matrices, and the distance between two families of POVMs
relative to a question distribution.

## Main definitions

- `MIPRE.hsInner`: the dimension-normalized Hilbert--Schmidt inner product
  `⟨A, B⟩_hs = τ(Aᴴ B)`, where `τ = Tr/d` is the dimension-normalized trace
  (blueprint `def:hs-norm`).
- `MIPRE.hsNormSq`: the squared dimension-normalized Hilbert--Schmidt norm
  `‖A‖²_hs = τ(Aᴴ A)` (blueprint `def:hs-norm`).
- `MIPRE.povmDistance`: the squared distance `𝔼_{x ∼ μ} ∑ₐ ‖M^x_a - N^x_a‖²_hs`
  between two families of POVMs (blueprint `def:distance`).
- `MIPRE.IsPOVMClose`: the δ-closeness relation `M ≈_δ N` of the blueprint.

## Implementation notes

- As elsewhere in the foundations, question distributions are bare real-valued
  functions: `povmDistance` and `IsPOVMClose` take any `μ : X → ℝ`, and results about
  them will assume nonnegativity and normalization as needed.
- `⟨A, A⟩_hs` is a nonnegative real for every `A`, but proving so requires a positivity
  argument; `hsNormSq` takes the real part `.re` so that the definition carries no
  proof obligations. Nonnegativity is recorded separately in `hsNormSq_nonneg`.
- The blueprint writes the POVM distance as `𝔼_{x ∼ μ} ∑ₐ τ((M^x_a - N^x_a)²)`; since
  differences of POVM elements are Hermitian, this agrees with the definition here (see
  `hsNormSq_of_isHermitian`).
-/

namespace MIPRE

open ComplexOrder Matrix

/-! ## The normalized Hilbert--Schmidt inner product -/

variable {n : Type*} [Fintype n]

/-- The dimension-normalized Hilbert--Schmidt inner product on square complex matrices
(blueprint `def:hs-norm`): `⟨A, B⟩_hs = τ(Aᴴ B)`, where `τ = Tr/d` is the
dimension-normalized trace. -/
noncomputable def hsInner (A B : Matrix n n ℂ) : ℂ :=
  (Aᴴ * B).trace / (Fintype.card n : ℂ)

/-- The squared dimension-normalized Hilbert--Schmidt norm on square complex matrices
(blueprint `def:hs-norm`): `‖A‖²_hs = τ(Aᴴ A)`, a nonnegative real
(`hsNormSq_nonneg`). -/
noncomputable def hsNormSq (A : Matrix n n ℂ) : ℝ :=
  (hsInner A A).re

theorem hsNormSq_nonneg (A : Matrix n n ℂ) : 0 ≤ hsNormSq A := by
  have h : (0 : ℂ) ≤ (Aᴴ * A).trace :=
    (Matrix.posSemidef_conjTranspose_mul_self A).trace_nonneg
  have hre : 0 ≤ (Aᴴ * A).trace.re := by
    simpa using (RCLike.nonneg_iff.mp h).1
  unfold hsNormSq hsInner
  rw [← Complex.ofReal_natCast, Complex.div_ofReal_re]
  exact div_nonneg hre (Nat.cast_nonneg _)

/-- For a Hermitian matrix, the squared normalized Hilbert--Schmidt norm is the
normalized trace of the square, which is the form used in blueprint `def:distance`. -/
theorem hsNormSq_of_isHermitian {A : Matrix n n ℂ} (hA : A.IsHermitian) :
    hsNormSq A = ((A * A).trace / (Fintype.card n : ℂ)).re := by
  unfold hsNormSq hsInner
  rw [hA.eq]

/-! ## POVM distance -/

variable {X A d : Type*} [Fintype X] [Fintype A] [Fintype d] [DecidableEq d]

/-- The squared distance between two families of POVMs relative to a question
distribution `μ` (blueprint `def:distance`):
`𝔼_{x ∼ μ} ∑ₐ ‖M^x_a - N^x_a‖²_hs`. -/
noncomputable def povmDistance (μ : X → ℝ) (M N : X → POVM A d) : ℝ :=
  ∑ x, μ x * ∑ a, hsNormSq (((M x).mats a).val - ((N x).mats a).val)

/-- Two families of POVMs are `δ`-close relative to the question distribution `μ`,
written `M^x_a ≈_δ N^x_a` in the blueprint (blueprint `def:distance`). -/
def IsPOVMClose (μ : X → ℝ) (δ : ℝ) (M N : X → POVM A d) : Prop :=
  povmDistance μ M N ≤ δ

/-! ## Constructions on POVMs -/

open scoped MatrixOrder in
/-- Relabel the outcomes of a POVM along `f : A → B` (data processing): the operator of
the outcome `b` is the sum of the operators of the outcomes `a` with `f a = b`. -/
noncomputable def POVM.map {B : Type*} [Fintype B] [DecidableEq B] (f : A → B)
    (M : POVM A d) : POVM B d where
  mats b := ∑ a ∈ Finset.univ.filter (fun a => f a = b), M.mats a
  nonneg b := by
    have h : (0 : Matrix d d ℂ) ≤ ∑ a ∈ Finset.univ.filter (fun a => f a = b), (M.mats a).val :=
      Finset.sum_nonneg fun a _ => Subtype.coe_le_coe.mpr (M.nonneg a)
    rw [← AddSubmonoidClass.coe_finsetSum] at h
    exact Subtype.coe_le_coe.mp h
  normalized := (Finset.sum_fiberwise Finset.univ f M.mats).trans M.normalized

/-- **A POVM is determined by its operators.** The remaining fields are propositions. -/
theorem POVM.ext' {M N : POVM A d} (h : ∀ a, (((M.mats a)).val) = (((N.mats a)).val)) : M = N := by
  have hm : M.mats = N.mats := funext fun a => Subtype.ext (h a)
  obtain ⟨mM, hM1, hM2⟩ := M
  obtain ⟨mN, hN1, hN2⟩ := N
  simp only at hm
  subst hm
  rfl

@[simp] theorem POVM.map_mats {B : Type*} [Fintype B] [DecidableEq B] (f : A → B) (M : POVM A d)
    (b : B) : (((M.map f).mats b).val)
      = ∑ a ∈ Finset.univ.filter fun a => f a = b, ((M.mats a).val) :=
  AddSubmonoidClass.coe_finsetSum _ _

/-- **Relabelling twice is relabelling once**: the level sets of `g ∘ f` are the unions of the
level sets of `f` along the level sets of `g`. -/
theorem POVM.map_map {B C : Type*} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    (M : POVM A d) (f : A → B) (g : B → C) :
    (M.map f).map g = M.map fun a => g (f a) := by
  classical
  refine POVM.ext' fun c => ?_
  have hmaps : ∀ a ∈ Finset.univ.filter fun a => g (f a) = c,
      f a ∈ Finset.univ.filter fun b => g b = c := fun a ha =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp ha).2⟩
  have hfil : ∀ b ∈ Finset.univ.filter fun b => g b = c,
      (Finset.univ.filter fun a => g (f a) = c).filter (fun a => f a = b)
        = Finset.univ.filter fun a => f a = b := by
    intro b hb
    rw [Finset.filter_filter]
    refine Finset.filter_congr fun a _ => ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩
    rw [h]
    exact (Finset.mem_filter.mp hb).2
  rw [POVM.map_mats, POVM.map_mats,
    ← Finset.sum_fiberwise_of_maps_to hmaps fun a => ((M.mats a).val)]
  exact Finset.sum_congr rfl fun b hb => by rw [POVM.map_mats, ← hfil b hb]

open scoped MatrixOrder in
/-- The measurement for the question `x` of a projective measurement family on the matrix
algebra `ℂ^{d×d}`, as a POVM (positivity follows from projectivity). -/
def ProjectiveMeasurement.toPOVM (P : ProjectiveMeasurement X A (Matrix d d ℂ)) (x : X) :
    POVM A d where
  mats a := ⟨P.M x a, selfAdjoint.mem_iff.mpr (P.selfAdjoint x a)⟩
  nonneg a := by
    have h := Matrix.posSemidef_conjTranspose_mul_self (P.M x a)
    rw [← Matrix.star_eq_conjTranspose, P.selfAdjoint x a, P.projective x a] at h
    exact Subtype.coe_le_coe.mp h.nonneg
  normalized := by
    apply Subtype.ext
    rw [AddSubmonoidClass.coe_finsetSum]
    exact P.normalized x

/-- The uniform distribution on a finite type, as a real-valued weight function. -/
noncomputable def uniform (X : Type*) [Fintype X] : X → ℝ := fun _ => (Fintype.card X : ℝ)⁻¹

/-! ## Inconsistency of two measurement families on a bipartite state -/

open Kronecker in
/-- The inconsistency of two families of POVMs `M` (acting on `ℂ^dA`) and `N` (acting on
`ℂ^dB`) with the same question and outcome alphabets, relative to a question distribution
`μ` and a bipartite state `ψ ∈ ℂ^dA ⊗ ℂ^dB = ℂ^(dA × dB)`: the probability that measuring
`M^x` on the first factor and `N^x` on the second factor yields different outcomes,
`𝔼_{x ∼ μ} ∑_{a ≠ b} ⟨ψ| M^x_a ⊗ N^x_b |ψ⟩`
(the consistency relation of JNVWY21qld, Definition 4.8, in its two-space form). The
tensor product is realized by the Kronecker product, as in `TensorProductStrategy.value`;
the probability is a nonnegative real, and we take the real part so that the definition
carries no proof obligation. -/
noncomputable def inconsistency {dA dB : Type*} [Fintype dA] [DecidableEq dA]
    [Fintype dB] [DecidableEq dB] [DecidableEq A]
    (μ : X → ℝ) (ψ : dA × dB → ℂ) (M : X → POVM A dA) (N : X → POVM A dB) : ℝ :=
  ∑ x, μ x * ∑ a, ∑ b, if a = b then 0 else
    (star ψ ⬝ᵥ ((((M x).mats a).val ⊗ₖ ((N x).mats b).val) *ᵥ ψ)).re

open Kronecker in
/-- **`inconsistency` is invariant under relabelling.** The questions may be relabelled by a
bijection matching the two distributions, and the outcomes by a bijection --- the *same* one on
both sides, since what is measured is whether the two agree. The state is untouched.

A reduction between two tests needs exactly this to carry a consistency conclusion back: the
question alphabets differ by a bijection (here coordinate reversal) and the outcome alphabets by
a relabelling of the low-degree polynomials. -/
theorem inconsistency_congr {X X' A A' dA dB : Type*} [Fintype X] [Fintype X'] [Fintype A]
    [Fintype A'] [DecidableEq A] [DecidableEq A'] [Fintype dA] [DecidableEq dA] [Fintype dB]
    [DecidableEq dB] (μ : X → ℝ) (μ' : X' → ℝ) (ψ : dA × dB → ℂ)
    (M : X → POVM A dA) (N : X → POVM A dB) (M' : X' → POVM A' dA) (N' : X' → POVM A' dB)
    (eX : X' ≃ X) (eA : A' ≃ A) (hμ : ∀ x', μ' x' = μ (eX x'))
    (hM : ∀ x' a', ((M' x').mats a').val = ((M (eX x')).mats (eA a')).val)
    (hN : ∀ x' b', ((N' x').mats b').val = ((N (eX x')).mats (eA b')).val) :
    inconsistency μ' ψ M' N' = inconsistency μ ψ M N := by
  classical
  unfold inconsistency
  refine Finset.sum_equiv eX (fun x' => by simp) (fun x' _ => ?_)
  rw [hμ x']
  refine congrArg (fun z : ℝ => μ (eX x') * z) ?_
  refine Finset.sum_equiv eA (fun a' => by simp) (fun a' _ => ?_)
  refine Finset.sum_equiv eA (fun b' => by simp) (fun b' _ => ?_)
  by_cases h : a' = b'
  · rw [if_pos h, if_pos (congrArg eA h)]
  · rw [if_neg h, if_neg (fun hc => h (eA.injective hc)), hM, hN]

end MIPRE

end

/- MIPRE.Foundations.Sign -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# The sign of a bit

`sgn x = (-1)^x` for `x : ZMod 2`, as a complex number. It is the character group of `𝔽₂` written
multiplicatively, and it is what every `±1`-observable in this development is built from: the
observable of a two-outcome measurement, the phase of a Weyl operator in characteristic two, and
the sign a Magic Square constraint carries.

Characteristic two is why this is a *sign* and not a root of unity. Over `𝔽_p` the generalized
Pauli operators carry phases `e^{2πi/p}`; this project's fields are always of admissible size
`q = 2^k`, so `p = 2` and every phase is real. That collapse is worth having in one place.
-/

noncomputable section

namespace MIPRE

/-- `(-1)^x` for a bit `x`. -/
def sgn (x : ZMod 2) : ℂ := if x.val = 1 then -1 else 1

theorem sgn_add (x y : ZMod 2) : sgn (x + y) = sgn x * sgn y := by
  have hx : x.val < 2 := ZMod.val_lt x
  have hy : y.val < 2 := ZMod.val_lt y
  rw [sgn, sgn, sgn, ZMod.val_add]
  interval_cases h : x.val <;> interval_cases h2 : y.val <;> norm_num

theorem sgn_mul_self (x : ZMod 2) : sgn x * sgn x = 1 := by
  rw [sgn]; split_ifs <;> norm_num

theorem star_sgn (x : ZMod 2) : star (sgn x) = sgn x := by
  rw [sgn]; split_ifs <;> norm_num

@[simp] theorem sgn_zero : sgn 0 = 1 := by rw [sgn]; norm_num

@[simp] theorem sgn_one : sgn 1 = -1 := by
  rw [sgn, show ZMod.val (1 : ZMod 2) = 1 from rfl, if_pos rfl]

/-- `sgn` turns a sum of bits into a product of signs: it is a character of `𝔽₂`. -/
theorem sgn_sum {α : Type*} (s : Finset α) (f : α → ZMod 2) :
    sgn (∑ i ∈ s, f i) = ∏ i ∈ s, sgn (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.prod_insert ha, sgn_add, ih]

/-- `sgn` takes values `±1`, hence modulus one. -/
theorem norm_sgn (x : ZMod 2) : ‖sgn x‖ = 1 := by
  rw [sgn]; split_ifs <;> norm_num

/-- Summing `sgn` over both bits gives zero: the character is nontrivial. -/
theorem sum_sgn : ∑ x : ZMod 2, sgn x = 0 := by
  rw [show (Finset.univ : Finset (ZMod 2)) = {0, 1} from by decide,
    Finset.sum_insert (by decide), Finset.sum_singleton, sgn_zero, sgn_one]
  ring

end MIPRE

end

end

/- MIPRE.Foundations.OperatorMatrix -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Matrices of operators on a finite direct sum of copies of a Hilbert space

For a complex Hilbert space `H` and a finite type `ι`, the `ℓ²` direct sum of `ι` copies of `H`
is the Hilbert space `H ⊗ ℂ^ι` (`OperatorMatrix.Ampl ι H`, the `ι`-fold *amplification* of
`H`). An `ι × ι` matrix of operators on `H` acts on it by `(M f) i = ∑ j, M i j (f j)`, and
this action is a unital `⋆`-algebra homomorphism from the matrices, with the conjugate
transpose, to the bounded operators, with the adjoint (`OperatorMatrix.toCLMStarAlgHom`). This
is what lets a construction written in the ring of operator matrices, where it is plain
algebra, be read as a statement about operators on a Hilbert space.

Three facts about the embedding of `H` as the `i₀`-th copy (`OperatorMatrix.emb`, the
embedding `ξ ↦ ξ ⊗ e_{i₀}` at a fixed unit vector of the ancilla `ℂ^ι`):

* it is isometric (`inner_emb_emb`, `norm_emb`);
* the compression of the operator of `M` to it is the entry `M i₀ i₀`
  (`inner_emb_toCLM_emb`);
* a diagonal matrix with constant entry `c` acts as `c ⊗ 1`, which the embedding intertwines
  with `c` (`toCLM_diagonal_emb`); such an operator is positive when `c` is
  (`isPositive_toCLM_diagonal`).

These are the finite ancillas of `planning/mipco-track.md` §5, Phase 1: `ι → H` with the
`PiLp 2` structure, in place of a tensor product of Hilbert spaces.
-/

namespace MIPRE

open scoped InnerProductSpace
open Matrix

namespace OperatorMatrix

variable (ι : Type*) (H : Type*)

/-- The `ℓ²` direct sum of `ι` copies of `H`, that is `H ⊗ ℂ^ι`. -/
abbrev Ampl : Type _ := PiLp 2 fun _ : ι => H

variable {ι H} [Fintype ι] [DecidableEq ι]
variable [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The operator of a matrix of operators: `(toCLM M f) i = ∑ j, M i j (f j)`. -/
noncomputable def toCLM (M : Matrix ι ι (H →L[ℂ] H)) : Ampl ι H →L[ℂ] Ampl ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : ι => H).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.pi fun i => ∑ j, M i j ∘L PiLp.proj 2 (fun _ : ι => H) j

omit [DecidableEq ι] [CompleteSpace H] in
@[simp]
theorem toCLM_apply (M : Matrix ι ι (H →L[ℂ] H)) (f : Ampl ι H) (i : ι) :
    toCLM M f i = ∑ j, M i j (f j) := by
  simp [toCLM]

omit [CompleteSpace H] in
theorem toCLM_diagonal_apply (d : ι → H →L[ℂ] H) (f : Ampl ι H) (i : ι) :
    toCLM (diagonal d) f i = d i (f i) := by
  rw [toCLM_apply, Finset.sum_eq_single i]
  · rw [diagonal_apply_eq]
  · intro j _ hj
    rw [diagonal_apply_ne _ (Ne.symm hj), _root_.zero_apply]
  · intro h
    exact absurd (Finset.mem_univ i) h

omit [CompleteSpace H] in
theorem toCLM_one : toCLM (1 : Matrix ι ι (H →L[ℂ] H)) = 1 := by
  ext f i
  rw [← diagonal_one, toCLM_diagonal_apply]
  rfl

omit [DecidableEq ι] [CompleteSpace H] in
theorem toCLM_mul (M N : Matrix ι ι (H →L[ℂ] H)) : toCLM (M * N) = toCLM M * toCLM N := by
  ext f i
  simp only [toCLM_apply, mul_apply_eq_comp, mul_apply, _root_.sum_apply, map_sum]
  exact Finset.sum_comm

omit [DecidableEq ι] [CompleteSpace H] in
theorem toCLM_add (M N : Matrix ι ι (H →L[ℂ] H)) : toCLM (M + N) = toCLM M + toCLM N := by
  ext f i
  simp [Finset.sum_add_distrib]

omit [DecidableEq ι] [CompleteSpace H] in
theorem toCLM_zero : toCLM (0 : Matrix ι ι (H →L[ℂ] H)) = 0 := by
  ext f i
  simp

omit [DecidableEq ι] in
/-- The operator of the conjugate transpose is the adjoint. -/
theorem toCLM_conjTranspose (M : Matrix ι ι (H →L[ℂ] H)) : toCLM Mᴴ = star (toCLM M) := by
  rw [ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.eq_adjoint_iff]
  intro f g
  simp only [PiLp.inner_apply, toCLM_apply, conjTranspose_apply, sum_inner, inner_sum,
    ContinuousLinearMap.star_eq_adjoint, ContinuousLinearMap.adjoint_inner_left]
  exact Finset.sum_comm

omit [CompleteSpace H] in
theorem toCLM_algebraMap (r : ℂ) :
    toCLM (algebraMap ℂ (Matrix ι ι (H →L[ℂ] H)) r) =
      algebraMap ℂ (Ampl ι H →L[ℂ] Ampl ι H) r := by
  ext f i
  rw [algebraMap_eq_diagonal, toCLM_diagonal_apply]
  simp [Algebra.algebraMap_eq_smul_one]

/-- **The action of operator matrices, as a unital `⋆`-algebra homomorphism.** -/
noncomputable def toCLMStarAlgHom :
    Matrix ι ι (H →L[ℂ] H) →⋆ₐ[ℂ] (Ampl ι H →L[ℂ] Ampl ι H) where
  toFun := toCLM
  map_one' := toCLM_one
  map_mul' := toCLM_mul
  map_zero' := toCLM_zero
  map_add' := toCLM_add
  commutes' := toCLM_algebraMap
  map_star' M := by rw [star_eq_conjTranspose, toCLM_conjTranspose]

@[simp]
theorem toCLMStarAlgHom_apply (M : Matrix ι ι (H →L[ℂ] H)) :
    toCLMStarAlgHom (ι := ι) (H := H) M = toCLM M :=
  rfl

theorem toCLM_sum {κ : Type*} (s : Finset κ) (M : κ → Matrix ι ι (H →L[ℂ] H)) :
    toCLM (∑ k ∈ s, M k) = ∑ k ∈ s, toCLM (M k) :=
  map_sum (toCLMStarAlgHom (ι := ι) (H := H)) M s

/-- **The amplification `c ↦ c ⊗ 1`**, the diagonal action of an operator, as a unital
`⋆`-algebra homomorphism. -/
noncomputable def amplify : (H →L[ℂ] H) →⋆ₐ[ℂ] (Ampl ι H →L[ℂ] Ampl ι H) where
  toFun c := toCLM (diagonal fun _ : ι => c)
  map_one' := by rw [diagonal_one, toCLM_one]
  map_mul' c d := by rw [← toCLM_mul, diagonal_mul_diagonal]
  map_zero' := by rw [diagonal_zero, toCLM_zero]
  map_add' c d := by rw [← toCLM_add, diagonal_add]
  commutes' r := by rw [← toCLM_algebraMap, algebraMap_eq_diagonal]; rfl
  map_star' c := by rw [← toCLM_conjTranspose, diagonal_conjTranspose]; rfl

theorem amplify_apply (c : H →L[ℂ] H) :
    (amplify : (H →L[ℂ] H) →⋆ₐ[ℂ] (Ampl ι H →L[ℂ] Ampl ι H)) c =
      toCLM (diagonal fun _ : ι => c) :=
  rfl

/-- The operator of a star projection of matrices is a star projection. -/
theorem isStarProjection_toCLM {P : Matrix ι ι (H →L[ℂ] H)} (hP : IsStarProjection P) :
    IsStarProjection (toCLM P) :=
  hP.map (toCLMStarAlgHom (ι := ι) (H := H))

/-- The operator of a star projection of matrices is positive. -/
theorem isPositive_toCLM_of_isStarProjection {P : Matrix ι ι (H →L[ℂ] H)}
    (hP : IsStarProjection P) : (toCLM P).IsPositive :=
  ContinuousLinearMap.IsPositive.of_isStarProjection (isStarProjection_toCLM hP)

/-- The diagonal action `c ⊗ 1` of a positive operator is positive. -/
theorem isPositive_toCLM_diagonal {c : H →L[ℂ] H} (hc : c.IsPositive) :
    (toCLM (diagonal fun _ : ι => c)).IsPositive := by
  rw [ContinuousLinearMap.isPositive_def']
  refine ⟨?_, fun f => ?_⟩
  · rw [IsSelfAdjoint, ← toCLM_conjTranspose, diagonal_conjTranspose]
    congr 2
    funext _
    exact hc.isSelfAdjoint.star_eq
  · rw [ContinuousLinearMap.reApplyInnerSelf_apply, PiLp.inner_apply, map_sum]
    refine Finset.sum_nonneg fun i _ => ?_
    rw [toCLM_diagonal_apply]
    exact hc.re_inner_nonneg_left (f i)

/-! ## The embedding at a coordinate -/

/-- The embedding of `H` as the `i₀`-th copy, `ξ ↦ ξ ⊗ e_{i₀}`. -/
noncomputable def emb (i₀ : ι) : H →L[ℂ] Ampl ι H :=
  (PiLp.continuousLinearEquiv 2 ℂ fun _ : ι => H).symm.toContinuousLinearMap ∘L
    ContinuousLinearMap.single ℂ (fun _ : ι => H) i₀

omit [Fintype ι] [CompleteSpace H] in
theorem emb_eq_single (i₀ : ι) (ξ : H) : emb i₀ ξ = PiLp.single 2 i₀ ξ := rfl

omit [Fintype ι] [CompleteSpace H] in
@[simp]
theorem emb_apply_self (i₀ : ι) (ξ : H) : emb i₀ ξ i₀ = ξ := by
  rw [emb_eq_single, PiLp.single_eq_same]

omit [Fintype ι] [CompleteSpace H] in
@[simp]
theorem emb_apply_of_ne {i₀ i : ι} (h : i ≠ i₀) (ξ : H) : emb i₀ ξ i = 0 := by
  rw [emb_eq_single, PiLp.single_eq_of_ne (p := 2) h]

omit [CompleteSpace H] in
theorem inner_emb_emb (i₀ : ι) (ξ η : H) :
    ⟪emb i₀ ξ, emb i₀ η⟫_ℂ = ⟪ξ, η⟫_ℂ := by
  rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
  · simp
  · intro i _ hi
    simp [emb_apply_of_ne hi]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

omit [CompleteSpace H] in
theorem norm_emb (i₀ : ι) (ξ : H) : ‖emb i₀ ξ‖ = ‖ξ‖ := by
  have h := inner_emb_emb i₀ ξ ξ
  rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at h
  have h' : ‖emb i₀ ξ‖ ^ 2 = ‖ξ‖ ^ 2 := by exact_mod_cast h
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 h'

omit [CompleteSpace H] in
/-- The compression of the operator of `M` to the `i₀`-th copy is the entry `M i₀ i₀`. -/
theorem inner_emb_toCLM_emb (M : Matrix ι ι (H →L[ℂ] H)) (i₀ : ι) (ξ η : H) :
    ⟪emb i₀ ξ, toCLM M (emb i₀ η)⟫_ℂ = ⟪ξ, M i₀ i₀ η⟫_ℂ := by
  have hcol : ∀ i, toCLM M (emb i₀ η) i = M i i₀ η := by
    intro i
    rw [toCLM_apply, Finset.sum_eq_single i₀]
    · rw [emb_apply_self]
    · intro j _ hj
      rw [emb_apply_of_ne hj, map_zero]
    · intro h
      exact absurd (Finset.mem_univ i₀) h
  rw [PiLp.inner_apply, Finset.sum_eq_single i₀]
  · rw [hcol, emb_apply_self]
  · intro i _ hi
    rw [emb_apply_of_ne hi, inner_zero_left]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

omit [CompleteSpace H] in
/-- A constant diagonal matrix acts as `c ⊗ 1`, which the embedding intertwines with `c`. -/
theorem toCLM_diagonal_emb (c : H →L[ℂ] H) (i₀ : ι) (ξ : H) :
    toCLM (diagonal fun _ : ι => c) (emb i₀ ξ) = emb i₀ (c ξ) := by
  ext i
  rw [toCLM_diagonal_apply]
  by_cases h : i = i₀
  · subst h
    rw [emb_apply_self, emb_apply_self]
  · rw [emb_apply_of_ne h, emb_apply_of_ne h, map_zero]

end OperatorMatrix

end MIPRE

end

/- MIPRE.Foundations.BlockOrder -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/







section

/-!
# The order of a matrix algebra over an ordered `⋆`-ring

The extension of a bipartite model by a finite register (`MIPRE.BipartiteModel.expand`) gives each
player the `n × n` matrices over the player's algebra. The analyses measure with positive operator
valued measures in the players' algebras (`MIPRE.POVMIn`), which need those algebras to be ordered;
matrices over an abstract ordered `⋆`-ring are not, in Mathlib. This file orders them the way a
`⋆`-algebra is ordered: `X ≤ Y` when `Y - X` is a sum of elements `Z⋆ Z` (`MatrixStar.instPartialOrderStar`,
with `StarOrderedRing` holding by construction).

That the relation is antisymmetric needs the entries' ring to be **proper** (`StarProper`):
`x⋆ x = 0` only for `x = 0`. Then an element of the cone has nonnegative diagonal entries, and a
vanishing diagonal entry kills its row and its column; so an element of the cone whose negative is
in the cone vanishes. The matrices are then proper again (`MatrixStar.instStarProper`), so the
construction iterates, which is what registers adjoined to registers need.

C⋆-algebras and their `⋆`-subalgebras are proper (`StarProper.of_cstarRing`,
`StarSubalgebra.instStarProper`), which covers the algebras of the commuting-operator model; the
complex matrices are (`MatrixStar.instStarProperComplex`), which covers the tensor-product model. The
order on the complex matrices themselves is Mathlib's positive semidefinite order
(`MatrixOrder`), not this one: `ℂ` is not given a `StarProper` instance, so this construction never
applies to `Matrix n n ℂ`.
-/

namespace MIPRE

/-- **A proper `⋆`-ring**: `x⋆ x = 0` only for `x = 0`. -/
class StarProper (R : Type*) [Mul R] [Star R] [Zero R] : Prop where
  /-- `x⋆ x = 0` forces `x = 0`. -/
  eq_zero_of_star_mul_self_eq_zero : ∀ x : R, star x * x = 0 → x = 0

theorem StarProper.of_cstarRing {R : Type*} [NonUnitalNormedRing R] [StarRing R] [CStarRing R] :
    StarProper R :=
  ⟨fun x h => (CStarRing.star_mul_self_eq_zero_iff x).mp h⟩

instance StarSubalgebra.instStarProper {A : Type*} [NormedRing A] [StarRing A] [CStarRing A]
    [NormedAlgebra ℂ A] [StarModule ℂ A] (S : StarSubalgebra ℂ A) : StarProper S :=
  ⟨fun x h => Subtype.ext ((CStarRing.star_mul_self_eq_zero_iff (x : A)).mp
    (congrArg Subtype.val h))⟩

namespace MatrixStar

open Finset Matrix

variable {n : Type*} [Fintype n]

open scoped ComplexOrder in
/-- **The complex matrices are proper**: `Xᴴ X = 0` forces `X = 0`. -/
instance instStarProperComplex [DecidableEq n] : StarProper (Matrix n n ℂ) :=
  ⟨fun X h => by
    rw [star_eq_conjTranspose] at h
    exact conjTranspose_mul_self_eq_zero.mp h⟩

variable {R : Type*} [Ring R] [StarRing R] [PartialOrder R] [StarOrderedRing R]

omit [Fintype n] in
private theorem eq_zero_of_nonneg_of_add {a b : R} (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a + b = 0) :
    a = 0 :=
  le_antisymm (by simpa [h] using le_add_of_nonneg_right (a := a) hb) ha

/-- The positive cone of the matrix algebra: the sums of elements `Z⋆ Z`. -/
abbrev cone (n R : Type*) [Fintype n] [Ring R] [StarRing R] : AddSubmonoid (Matrix n n R) :=
  AddSubmonoid.closure (Set.range fun Z : Matrix n n R => star Z * Z)

variable [StarProper R]

/-- **An element of the cone has nonnegative diagonal entries, and a vanishing diagonal entry
kills its row and its column.** -/
theorem diag_of_mem_cone {c : Matrix n n R} (hc : c ∈ cone n R) (i : n) :
    0 ≤ c i i ∧ (c i i = 0 → ∀ j, c i j = 0 ∧ c j i = 0) := by
  induction hc using AddSubmonoid.closure_induction with
  | mem c hc =>
    obtain ⟨Z, rfl⟩ := hc
    dsimp only
    have hterm : ∀ k, 0 ≤ star (Z k i) * Z k i := fun k => star_mul_self_nonneg _
    have hdiag : (star Z * Z) i i = ∑ k, star (Z k i) * Z k i := by
      simp only [Matrix.mul_apply, Matrix.star_apply]
    refine ⟨hdiag ▸ sum_nonneg fun k _ => hterm k, fun h0 j => ?_⟩
    rw [hdiag] at h0
    have hz : ∀ k, Z k i = 0 := fun k => StarProper.eq_zero_of_star_mul_self_eq_zero _
      ((sum_eq_zero_iff_of_nonneg fun k _ => hterm k).mp h0 k (mem_univ k))
    constructor
    · simp only [Matrix.mul_apply, Matrix.star_apply, hz, star_zero, zero_mul, sum_const_zero]
    · simp only [Matrix.mul_apply, Matrix.star_apply, hz, mul_zero, sum_const_zero]
  | zero => exact ⟨le_rfl, fun _ j => ⟨rfl, rfl⟩⟩
  | add a b _ _ ha hb =>
    refine ⟨by simpa only [Matrix.add_apply] using add_nonneg ha.1 hb.1, fun h0 j => ?_⟩
    rw [Matrix.add_apply] at h0
    have ha0 := eq_zero_of_nonneg_of_add ha.1 hb.1 h0
    have hb0 : b i i = 0 := by rwa [ha0, zero_add] at h0
    obtain ⟨ha1, ha2⟩ := ha.2 ha0 j
    obtain ⟨hb1, hb2⟩ := hb.2 hb0 j
    exact ⟨by rw [Matrix.add_apply, ha1, hb1, add_zero], by rw [Matrix.add_apply, ha2, hb2, add_zero]⟩

/-- An element of the cone whose negative is in the cone vanishes. -/
theorem eq_zero_of_mem_cone_of_add {p q : Matrix n n R} (hp : p ∈ cone n R) (hq : q ∈ cone n R)
    (h : p + q = 0) : p = 0 := by
  ext i j
  have hii : p i i = 0 :=
    eq_zero_of_nonneg_of_add (diag_of_mem_cone hp i).1 (diag_of_mem_cone hq i).1
      (by rw [← Matrix.add_apply, h, Matrix.zero_apply])
  exact ((diag_of_mem_cone hp i).2 hii j).1

/-- **The order of the matrix algebra over a proper ordered `⋆`-ring**: `X ≤ Y` when `Y - X` is
a sum of elements `Z⋆ Z`. -/
instance instPartialOrderStar : PartialOrder (Matrix n n R) where
  le X Y := ∃ p, p ∈ cone n R ∧ Y = X + p
  le_refl X := ⟨0, zero_mem _, (add_zero X).symm⟩
  le_trans X Y W := by
    rintro ⟨p, hp, rfl⟩ ⟨q, hq, rfl⟩
    exact ⟨p + q, add_mem hp hq, add_assoc _ _ _⟩
  le_antisymm X Y := by
    rintro ⟨p, hp, rfl⟩ ⟨q, hq, hq'⟩
    have hpq : p + q = 0 := by
      have := congrArg (· - X) hq'
      simpa [add_assoc] using this.symm
    rw [eq_zero_of_mem_cone_of_add hp hq hpq, add_zero]

instance instStarOrderedRing : StarOrderedRing (Matrix n n R) where
  le_iff _ _ := Iff.rfl

/-- **A nonnegative matrix has nonnegative diagonal entries.** -/
theorem diag_nonneg {M : Matrix n n R} (h : 0 ≤ M) (i : n) : 0 ≤ M i i := by
  obtain ⟨p, hp, rfl⟩ := h
  simpa only [zero_add] using (diag_of_mem_cone hp i).1

/-- **The matrices over a proper ordered `⋆`-ring are proper.** -/
instance instStarProper : StarProper (Matrix n n R) :=
  ⟨fun Z h => by
    ext k i
    have hterm : ∀ k, 0 ≤ star (Z k i) * Z k i := fun k => star_mul_self_nonneg _
    have hdiag : (star Z * Z) i i = ∑ k, star (Z k i) * Z k i := by
      simp only [Matrix.mul_apply, Matrix.star_apply]
    rw [h, Matrix.zero_apply] at hdiag
    exact StarProper.eq_zero_of_star_mul_self_eq_zero _
      ((sum_eq_zero_iff_of_nonneg fun k _ => hterm k).mp hdiag.symm k (mem_univ k))⟩

end MatrixStar

/-- **A nonnegative real multiple of a nonnegative element is nonnegative**, in a star-ordered
complex `⋆`-algebra: `r • z⋆ z = (√r • z)⋆ (√r • z)`. -/
theorem real_smul_nonneg {A : Type*} [Ring A] [StarRing A] [Algebra ℂ A] [StarModule ℂ A]
    [PartialOrder A] [StarOrderedRing A] {r : ℝ} (hr : 0 ≤ r) {a : A} (ha : 0 ≤ a) :
    0 ≤ (r : ℂ) • a := by
  rw [StarOrderedRing.nonneg_iff] at ha ⊢
  induction ha using AddSubmonoid.closure_induction with
  | mem x hx =>
    obtain ⟨z, rfl⟩ := hx
    refine AddSubmonoid.subset_closure ⟨((Real.sqrt r : ℝ) : ℂ) • z, ?_⟩
    dsimp only
    rw [star_smul, show star ((Real.sqrt r : ℝ) : ℂ) = ((Real.sqrt r : ℝ) : ℂ) from
      Complex.conj_ofReal _, smul_mul_smul_comm, ← Complex.ofReal_mul, Real.mul_self_sqrt hr]
  | zero => simp
  | add x y _ _ hx hy => rw [smul_add]; exact add_mem hx hy

end MIPRE

end

/- MIPRE.Foundations.Dilation -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Naimark dilation against a fixed state

A POVM is the compression of a projective measurement on a larger space. What the applications
need is more than that: a whole *question-indexed family* of POVMs must be the compression of a
family of projective measurements by **one** question-independent isometry, because the state
the expectations are taken against is shared and must not depend on the question.
`exists_projective_dilation` is that statement, and the unitary extension
(`exists_unitary_extending`) is the step that buys it.

This file was extracted from `MIPRE/Background/Repetition/Entangled.lean`, where it was written
for the dilation direction of `lem:povm-value-eq`. It is generic mathematics --- matrices, an
ancilla register, and the completion of an orthonormal family to a basis --- and it reaches
none of the vendored trees, but `Entangled.lean` imports the 71k-line vendored
`Repetition/TenProofs/QuantumParallelRepetition`, and `MIPRE/LCS/` may not import
`MIPRE/Background/` at all. The second consumer is blueprint `lem:ms-direct-anticomm`, whose
proof dilates each of the Magic Square's six constraint POVMs against one shared ancilla, so
the code has to live outside `MIPRE/Background/` to be usable at all.

The Born-rule transport lemmas at the end travel with it: they are how a dilated projective
measurement is compressed back, and they say nothing about repetition either.
-/

namespace MIPRE

open Matrix
open scoped ComplexOrder Kronecker MatrixOrder

/-! ## Naimark dilation of a question-indexed family

The second input to the dilation direction. A POVM dilates to an isometry into one extra
register (`exists_isometry_of_povm`); extending that isometry to a unitary turns it into a
*projective* measurement on the larger space whose expectations against a **fixed** state are
the POVM's. The extension is what makes the construction work for a whole question-indexed
family at once: the isometry depends on the question, the state must not. -/

/-- The ancilla projection `1 ⊗ |a⟩⟨a|` on `d × A`: the identity on the first factor and the
rank-one projection onto `a` on the second. It is a diagonal matrix, and saying so is what
makes the dilation computations below elementary. -/
def ancillaProj (d : Type*) [DecidableEq d] {A : Type*} [DecidableEq A] (a : A) :
    Matrix (d × A) (d × A) ℂ :=
  Matrix.diagonal fun p => if p.2 = a then 1 else 0

theorem ancillaProj_conjTranspose {d A : Type*} [DecidableEq d] [DecidableEq A] (a : A) :
    (ancillaProj d a)ᴴ = ancillaProj d a := by
  rw [ancillaProj, Matrix.diagonal_conjTranspose]
  congr 1
  funext p
  simp only [Pi.star_apply]
  split_ifs <;> simp

theorem ancillaProj_mul_self {d A : Type*} [Fintype d] [DecidableEq d] [Fintype A]
    [DecidableEq A] (a : A) :
    ancillaProj d a * ancillaProj d a = ancillaProj d a := by
  rw [ancillaProj, Matrix.diagonal_mul_diagonal]
  congr 1
  funext p
  split_ifs <;> simp

theorem sum_ancillaProj {d A : Type*} [DecidableEq d] [Fintype A] [DecidableEq A] :
    ∑ a : A, ancillaProj d a = (1 : Matrix (d × A) (d × A) ℂ) := by
  ext p q
  rw [Matrix.sum_apply]
  by_cases h : p = q
  · subst h
    simp [ancillaProj, Matrix.one_apply_eq]
  · simp [ancillaProj, Matrix.diagonal_apply_ne _ h, Matrix.one_apply_ne h]

/-- Every POVM dilates to an isometry into one extra register: there is `V` with `Vᴴ V = 1`
and `Vᴴ (1 ⊗ |a⟩⟨a|) V = E a`. Only the factorization of a positive semidefinite matrix is
used, not a square root: with `E a = (K a)ᴴ (K a)`, the isometry is
`V : v ↦ ∑ a, (K a v) ⊗ |a⟩`. -/
theorem exists_isometry_of_povm {d A : Type*} [Fintype d] [DecidableEq d]
    [Fintype A] [DecidableEq A] {E : A → Matrix d d ℂ}
    (hpos : ∀ a, (E a).PosSemidef) (hsum : ∑ a, E a = 1) :
    ∃ V : Matrix (d × A) d ℂ, Vᴴ * V = 1 ∧
      ∀ a : A, Vᴴ * (ancillaProj d a * V) = E a := by
  classical
  choose K hK using fun a : A => CStarAlgebra.nonneg_iff_eq_star_mul_self.mp (hpos a).nonneg
  have hKE : ∀ (a : A) (j k : d),
      E a j k = ∑ i : d, (starRingEnd ℂ) (K a i j) * K a i k := by
    intro a j k
    rw [hK a]
    simp [Matrix.mul_apply, Matrix.star_apply]
  set V : Matrix (d × A) d ℂ := Matrix.of fun p j => K p.2 p.1 j with hVdef
  refine ⟨V, ?_, ?_⟩
  · ext j k
    have h1 : (Vᴴ * V) j k = ∑ i : d, ∑ a : A, (starRingEnd ℂ) (K a i j) * K a i k := by
      simp [hVdef, Matrix.mul_apply, Matrix.conjTranspose_apply, Fintype.sum_prod_type]
    rw [h1, Finset.sum_comm]
    have h2 : ∑ a : A, ∑ i : d, (starRingEnd ℂ) (K a i j) * K a i k = ∑ a : A, E a j k :=
      Finset.sum_congr rfl fun a _ => (hKE a j k).symm
    rw [h2, ← Matrix.sum_apply, hsum]
  · intro a
    ext j k
    have hAV : ∀ (p : d × A) (m : d),
        (ancillaProj d a * V) p m = if p.2 = a then K p.2 p.1 m else 0 := by
      intro p m
      rw [ancillaProj, Matrix.diagonal_mul, hVdef]
      split_ifs <;> simp
    have h3 : (Vᴴ * (ancillaProj d a * V)) j k
        = ∑ i : d, (starRingEnd ℂ) (K a i j) * K a i k := by
      rw [Matrix.mul_apply, Fintype.sum_prod_type]
      simp only [hAV, Matrix.conjTranspose_apply, mul_ite, mul_zero]
      simp [hVdef]
    rw [h3, ← hKE a j k]

/-- The isometry `d → d × A` that pads a vector with the fixed ancilla state `|a₀⟩`. -/
def ancillaEmbed (d : Type*) [DecidableEq d] {A : Type*} [DecidableEq A] (a₀ : A) :
    Matrix (d × A) d ℂ :=
  Matrix.of fun p j => if p = (j, a₀) then 1 else 0

theorem ancillaEmbed_isometry {d A : Type*} [Fintype d] [DecidableEq d]
    [Fintype A] [DecidableEq A] (a₀ : A) :
    (ancillaEmbed d a₀)ᴴ * ancillaEmbed d a₀ = (1 : Matrix d d ℂ) := by
  ext j k
  rw [Matrix.mul_apply, Finset.sum_eq_single (k, a₀)]
  · by_cases h : j = k
    · subst h
      simp [ancillaEmbed]
    · simp [ancillaEmbed, Matrix.one_apply_ne h, Prod.mk.injEq, Ne.symm h]
  · intro p _ hp
    simp [ancillaEmbed, hp]
  · simp

/-- Any isometry into `d × A` extends to a unitary of `d × A` agreeing with it on the
`a₀`-slice: `U · (ancillaEmbed d a₀) = V`. This is the completion of an orthonormal family to
an orthonormal basis, imported from Mathlib as
`Orthonormal.exists_orthonormalBasis_extension_of_card_eq`; it is the step that lets a whole
question-indexed family of POVMs be dilated against one fixed state. -/
theorem exists_unitary_extending {d A : Type*} [Fintype d] [DecidableEq d]
    [Fintype A] [DecidableEq A] (a₀ : A) {V : Matrix (d × A) d ℂ}
    (hV : Vᴴ * V = (1 : Matrix d d ℂ)) :
    ∃ U : Matrix (d × A) (d × A) ℂ, Uᴴ * U = 1 ∧ U * ancillaEmbed d a₀ = V := by
  classical
  set w : (d × A) → EuclideanSpace ℂ (d × A) :=
    fun p => WithLp.toLp 2 (fun q => V q p.1) with hw
  have hinner : ∀ p q : d × A, inner ℂ (w p) (w q) = (Vᴴ * V) p.1 q.1 := by
    intro p q
    rw [hw, EuclideanSpace.inner_toLp_toLp, Matrix.mul_apply]
    simp [dotProduct, Matrix.conjTranspose_apply, mul_comm]
  have hortho : Orthonormal ℂ (Set.domRestrict {p : d × A | p.2 = a₀} w) := by
    rw [orthonormal_iff_ite]
    intro p q
    have hpq : inner ℂ (w (p : d × A)) (w (q : d × A))
        = (1 : Matrix d d ℂ) (p : d × A).1 (q : d × A).1 := by
      rw [hinner, hV]
    have hiff : (p = q) ↔ ((p : d × A).1 = (q : d × A).1) := by
      refine ⟨fun h => by rw [h], fun h => Subtype.ext (Prod.ext h ?_)⟩
      have hp : (p : d × A).2 = a₀ := p.property
      have hq : (q : d × A).2 = a₀ := q.property
      rw [hp, hq]
    show inner ℂ (w (p : d × A)) (w (q : d × A)) = _
    rw [hpq, Matrix.one_apply]
    by_cases h : p = q
    · simp [h]
    · have h' : ¬((p : d × A).1 = (q : d × A).1) := fun hc => h (hiff.mpr hc)
      rw [if_neg h, if_neg h']
  obtain ⟨b, hb⟩ := hortho.exists_orthonormalBasis_extension_of_card_eq finrank_euclideanSpace
  have hbb : ∀ p p' : d × A,
      ∑ q : d × A, star ((b p : EuclideanSpace ℂ (d × A)) q) * (b p' q)
        = if p = p' then (1 : ℂ) else 0 := by
    intro p p'
    rw [← orthonormal_iff_ite.mp b.orthonormal p p', EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, mul_comm]
  refine ⟨Matrix.of fun q p => (b p : EuclideanSpace ℂ (d × A)) q, ?_, ?_⟩
  · ext p p'
    rw [Matrix.mul_apply]
    simp only [Matrix.conjTranspose_apply, Matrix.of_apply]
    rw [hbb, Matrix.one_apply]
  · ext q j
    rw [Matrix.mul_apply, Finset.sum_eq_single (j, a₀)]
    · have hj : b (j, a₀) = w (j, a₀) := hb _ rfl
      simp [ancillaEmbed, hj, hw]
    · intro p _ hp
      simp [ancillaEmbed, hp]
    · simp

/-- **Naimark dilation of a question-indexed POVM family against a fixed state.** A family of
POVMs `{E^x_a}` on `d` is the compression, by the *single* question-independent isometry
`ancillaEmbed d a₀`, of a family of genuinely *projective* measurements `{P^x_a}` on `d × A`.
That the compression does not depend on the question is what lets the dilation be applied to a
fixed shared state, and it is why the unitary extension of the previous step was needed. -/
theorem exists_projective_dilation {d A X : Type*} [Fintype d] [DecidableEq d]
    [Fintype A] [DecidableEq A] (a₀ : A) {E : X → A → Matrix d d ℂ}
    (hpos : ∀ x a, (E x a).PosSemidef) (hsum : ∀ x, ∑ a, E x a = 1) :
    ∃ P : X → A → Matrix (d × A) (d × A) ℂ,
      (∀ x a, star (P x a) = P x a) ∧
      (∀ x a, P x a * P x a = P x a) ∧
      (∀ x, ∑ a, P x a = 1) ∧
      (∀ x a, (ancillaEmbed d a₀)ᴴ * (P x a * ancillaEmbed d a₀) = E x a) := by
  classical
  choose V hViso hVE using fun x : X => exists_isometry_of_povm (hpos x) (hsum x)
  choose U hUiso hUV using fun x : X => exists_unitary_extending a₀ (hViso x)
  have hUU : ∀ x, U x * (U x)ᴴ = 1 := fun x => mul_eq_one_comm.mp (hUiso x)
  refine ⟨fun x a => (U x)ᴴ * (ancillaProj d a * U x), ?_, ?_, ?_, ?_⟩
  · intro x a
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
      Matrix.conjTranspose_conjTranspose, ancillaProj_conjTranspose, Matrix.mul_assoc]
  · intro x a
    have h : (U x)ᴴ * (ancillaProj d a * U x) * ((U x)ᴴ * (ancillaProj d a * U x))
        = (U x)ᴴ * (ancillaProj d a * (U x * (U x)ᴴ * (ancillaProj d a * U x))) := by
      simp only [Matrix.mul_assoc]
    rw [h, hUU, Matrix.one_mul, ← Matrix.mul_assoc (ancillaProj d a) (ancillaProj d a) (U x),
      ancillaProj_mul_self]
  · intro x
    have h : ∑ a : A, (U x)ᴴ * (ancillaProj d a * U x)
        = (U x)ᴴ * ((∑ a : A, ancillaProj d a) * U x) := by
      rw [Finset.sum_mul, Finset.mul_sum]
    rw [h, sum_ancillaProj, Matrix.one_mul, hUiso]
  · intro x a
    have h : (ancillaEmbed d a₀)ᴴ * ((U x)ᴴ * (ancillaProj d a * U x) * ancillaEmbed d a₀)
        = (U x * ancillaEmbed d a₀)ᴴ * (ancillaProj d a * (U x * ancillaEmbed d a₀)) := by
      rw [Matrix.conjTranspose_mul]
      simp only [Matrix.mul_assoc]
    rw [h, hUV, hVE]

/-! ## Transport of Born-rule expectations

Three ways a quadratic form `⟨v| M |v⟩` moves: along a bijective reindexing of the space,
along an arbitrary linear map (which is how a dilation is compressed back), and the
special case `M = 1` that transports unit vectors. -/

/-- Reindexing the space by a bijection changes no Born-rule expectation. -/
theorem dotProduct_mulVec_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ)
    (M : Matrix κ κ ℂ) (v : κ → ℂ) :
    star (v ∘ e) ⬝ᵥ ((M.submatrix e e) *ᵥ (v ∘ e)) = star v ⬝ᵥ (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.submatrix_apply, Function.comp_apply,
    Pi.star_apply]
  rw [← Equiv.sum_comp e fun k => star (v k) * ∑ k' : κ, M k k' * v k']
  exact Finset.sum_congr rfl fun i _ => by
    rw [Equiv.sum_comp e fun k' => M (e i) k' * v k']

/-- Reindexing the space by a bijection preserves the norm. -/
theorem dotProduct_comp_equiv {ι κ : Type*} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (v : κ → ℂ) :
    star (v ∘ e) ⬝ᵥ (v ∘ e) = star v ⬝ᵥ v := by
  simp only [dotProduct, Function.comp_apply, Pi.star_apply]
  exact Equiv.sum_comp e fun k => star (v k) * v k

/-- Pulling a Born-rule expectation back along a linear map `W` conjugates the observable:
`⟨Wv| M |Wv⟩ = ⟨v| Wᴴ M W |v⟩`. With `W` an isometry and `M` a projection this is how a
dilated projective measurement compresses back to the POVM it came from. -/
theorem dotProduct_mulVec_conj {ι κ : Type*} [Fintype ι] [Fintype κ]
    (W : Matrix κ ι ℂ) (M : Matrix κ κ ℂ) (v : ι → ℂ) :
    star (W *ᵥ v) ⬝ᵥ (M *ᵥ (W *ᵥ v)) = star v ⬝ᵥ ((Wᴴ * (M * W)) *ᵥ v) := by
  rw [Matrix.mulVec_mulVec, Matrix.star_mulVec, ← Matrix.dotProduct_mulVec,
    Matrix.mulVec_mulVec]
end MIPRE

end

/- MIPRE.Foundations.StateModel -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/





section

/-!
# A state on a represented `⋆`-algebra

The state calculus of `MIPRE/Foundations/OpCalculus.lean` is about operators on a Hilbert space.
The analyses write their operators in an algebra: matrices on `ℂ^N`, or elements of the players'
algebras. A **state model** (`StateModel 𝒞`) is the bridge: a complex Hilbert space `H` with a
state `ψ`, and a `⋆`-algebra `𝒞` represented on `H` by a `⋆`-homomorphism `π`. Its state norm,
bound and quadratic form are those of `π T`:

* `M.snorm T = ‖π T ψ‖`,
* `M.Bnd T K`, the bound `‖π T v‖ ≤ K ‖v‖` for every `v`,
* `M.qform T = Re ⟨ψ, π T ψ⟩`,

with the rules of the calculus restated in `𝒞`, so that a chain of estimates about products and
sums in `𝒞` never has to push `π` through them by hand.

The matrix calculus of `MIPRE/Foundations/OpBound.lean` is this calculus in the model
`StateModel.mat v`: `𝒞 = M_N(ℂ)` acting on `EuclideanSpace ℂ N` through `Matrix.toEuclideanCLM`,
with the state `v`. Its state norm is literally the matrix one (`snorm_mat`), and so are its
products and sums: a matrix statement is the generic statement in that model, with no operator
pushed through anything. This is why the algebra is a parameter rather than always `H →L[ℂ] H`:
the elaborator never has to move `Matrix.toEuclideanCLM` across a product.
-/

namespace MIPRE

open scoped InnerProductSpace

universe u v

/-- **A state model**: a complex Hilbert space with a state, and a `⋆`-algebra represented on it
by a `⋆`-homomorphism. -/
structure StateModel (𝒞 : Type v) [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] where
  /-- The Hilbert space. -/
  H : Type u
  [normedAddCommGroup : NormedAddCommGroup H]
  [innerProductSpace : InnerProductSpace ℂ H]
  [completeSpace : CompleteSpace H]
  /-- The state. -/
  ψ : H
  /-- The representation of the algebra. -/
  π : 𝒞 →⋆ₐ[ℂ] (H →L[ℂ] H)

attribute [instance] StateModel.normedAddCommGroup StateModel.innerProductSpace
  StateModel.completeSpace

namespace StateModel

variable {𝒞 : Type v} [Ring 𝒞] [StarRing 𝒞] [Algebra ℂ 𝒞] (M : StateModel.{u} 𝒞)

/-! ## The calculus -/

/-- `‖π T ψ‖`. -/
noncomputable def snorm (T : 𝒞) : ℝ := Op.snorm M.ψ (M.π T)

/-- `Re ⟨ψ, π T ψ⟩`. -/
noncomputable def qform (T : 𝒞) : ℝ := Op.qform M.ψ (M.π T)

/-- `‖π T v‖ ≤ K ‖v‖` for every `v`. -/
def Bnd (T : 𝒞) (K : ℝ) : Prop := Op.Bnd (M.π T) K

theorem snorm_nonneg (T : 𝒞) : 0 ≤ M.snorm T := Op.snorm_nonneg _ _

theorem snorm_add_le (T T' : 𝒞) : M.snorm (T + T') ≤ M.snorm T + M.snorm T' := by
  unfold snorm
  rw [map_add]
  exact Op.snorm_add_le _ _ _

theorem snorm_sub_le (T T' : 𝒞) : M.snorm (T - T') ≤ M.snorm T + M.snorm T' := by
  unfold snorm
  rw [map_sub]
  exact Op.snorm_sub_le _ _ _

theorem snorm_sub_comm (T T' : 𝒞) : M.snorm (T - T') = M.snorm (T' - T) := by
  unfold snorm
  rw [map_sub, map_sub]
  exact Op.snorm_sub_comm _ _ _

theorem snorm_smul (c : ℂ) (T : 𝒞) : M.snorm (c • T) = ‖c‖ * M.snorm T := by
  unfold snorm
  rw [map_smul]
  exact Op.snorm_smul _ _ _

theorem snorm_neg (T : 𝒞) : M.snorm (-T) = M.snorm T := by
  unfold snorm
  rw [map_neg]
  exact norm_neg _

theorem snorm_zero : M.snorm 0 = 0 := by
  unfold snorm
  rw [map_zero]
  exact norm_zero

theorem snorm_one (hψ : ‖M.ψ‖ = 1) : M.snorm 1 = 1 := by
  unfold snorm
  rw [map_one]
  exact Op.snorm_one _ hψ

/-- The triangle inequality over a finite sum. -/
theorem snorm_sum_le {ι : Type*} (s : Finset ι) (f : ι → 𝒞) :
    M.snorm (∑ i ∈ s, f i) ≤ ∑ i ∈ s, M.snorm (f i) := by
  unfold snorm
  rw [map_sum]
  exact Op.snorm_sum_le _ _ _

/-- A bound in front of anything. -/
theorem snorm_mul_le {T : 𝒞} {K : ℝ} (h : M.Bnd T K) (T' : 𝒞) :
    M.snorm (T * T') ≤ K * M.snorm T' := by
  unfold snorm
  rw [map_mul]
  exact Op.snorm_mul_le _ h _

/-- An isometry of `𝒞` is represented by an isometry. -/
theorem star_π_mul_self {T : 𝒞} (h : star T * T = 1) : star (M.π T) * M.π T = 1 := by
  rw [← map_star, ← map_mul, h, map_one]

/-- An isometry in front changes nothing. -/
theorem snorm_mul_of_isometry {T : 𝒞} (h : star T * T = 1) (T' : 𝒞) :
    M.snorm (T * T') = M.snorm T' := by
  unfold snorm
  rw [map_mul]
  exact Op.snorm_mul_of_isometry _ (M.star_π_mul_self h) _

/-- **Replacing an operator by an isometry it is close to, in front of anything.** -/
theorem snorm_mul_swap {W WD Z : 𝒞} {δ K : ℝ} (hWD : star WD * WD = 1)
    (hcomm : WD * Z = Z * WD) (hZ : M.Bnd Z K) (hK : 0 ≤ K) (hd : M.snorm (W - WD) ≤ δ) :
    M.snorm (Z * W) ≤ M.snorm Z + K * δ := by
  unfold snorm at hd ⊢
  rw [map_mul]
  refine Op.snorm_mul_swap _ (M.star_π_mul_self hWD) ?_ hZ hK ?_
  · rw [← map_mul, hcomm, map_mul]
  · rwa [← map_sub]

theorem qform_add (T T' : 𝒞) : M.qform (T + T') = M.qform T + M.qform T' := by
  unfold qform
  rw [map_add]
  exact Op.qform_add _ _ _

theorem qform_sub (T T' : 𝒞) : M.qform (T - T') = M.qform T - M.qform T' := by
  unfold qform
  rw [map_sub]
  exact Op.qform_sub _ _ _

theorem qform_smul_real (r : ℝ) (T : 𝒞) : M.qform ((r : ℂ) • T) = r * M.qform T := by
  unfold qform
  rw [map_smul]
  exact Op.qform_smul_real _ _ _

theorem qform_zero : M.qform 0 = 0 := by
  unfold qform
  rw [map_zero]
  exact Op.qform_zero _

theorem qform_sum {ι : Type*} (s : Finset ι) (f : ι → 𝒞) :
    M.qform (∑ i ∈ s, f i) = ∑ i ∈ s, M.qform (f i) := by
  unfold qform
  rw [map_sum]
  exact Op.qform_sum _ _ _

theorem qform_one (hψ : ‖M.ψ‖ = 1) : M.qform 1 = 1 := by
  unfold qform
  rw [map_one]
  exact Op.qform_one _ hψ

/-- **The squared state norm is the quadratic form of `T* T`.** -/
theorem snorm_sq_eq_qform (T : 𝒞) : M.snorm T ^ 2 = M.qform (star T * T) := by
  unfold snorm qform
  rw [map_mul, map_star]
  exact Op.snorm_sq_eq_qform _ _

/-- **The quadratic form of an element represented by a positive operator is nonnegative.** -/
theorem qform_nonneg {T : 𝒞} (h : 0 ≤ M.π T) : 0 ≤ M.qform T :=
  Op.qform_nonneg_of_nonneg _ h

theorem Bnd.add {T T' : 𝒞} {K L : ℝ} (h : M.Bnd T K) (h' : M.Bnd T' L) :
    M.Bnd (T + T') (K + L) := by
  unfold Bnd at *
  rw [map_add]
  exact h.add h'

theorem Bnd.sub {T T' : 𝒞} {K L : ℝ} (h : M.Bnd T K) (h' : M.Bnd T' L) :
    M.Bnd (T - T') (K + L) := by
  unfold Bnd at *
  rw [map_sub]
  exact h.sub h'

theorem Bnd.mul {T T' : 𝒞} {K L : ℝ} (hK : 0 ≤ K) (h : M.Bnd T K) (h' : M.Bnd T' L) :
    M.Bnd (T * T') (K * L) := by
  unfold Bnd at *
  rw [map_mul]
  exact h.mul hK h'

theorem bnd_one_of_isometry {T : 𝒞} (h : star T * T = 1) : M.Bnd T 1 :=
  Op.bnd_one_of_isometry (M.star_π_mul_self h)

/-- **An orthogonal projection of `𝒞` is bounded by one.** -/
theorem bnd_one_of_isStarProjection {P : 𝒞} (hP : IsStarProjection P) : M.Bnd P 1 :=
  Op.bnd_one_of_isStarProjection (hP.map M.π)

/-! ## Triangle inequalities for families -/

/-- The triangle inequality for a family of deviations, at the usual cost of a factor two. -/
theorem sum_snorm_sq_triangle {ι : Type*} (s : Finset ι) (P Q R : ι → 𝒞) :
    ∑ i ∈ s, M.snorm (P i - R i) ^ 2
      ≤ 2 * ∑ i ∈ s, M.snorm (P i - Q i) ^ 2 + 2 * ∑ i ∈ s, M.snorm (Q i - R i) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have htri : M.snorm (P i - R i) ≤ M.snorm (P i - Q i) + M.snorm (Q i - R i) := by
    rw [show P i - R i = (P i - Q i) + (Q i - R i) by abel]
    exact M.snorm_add_le _ _
  nlinarith [M.snorm_nonneg (P i - Q i), M.snorm_nonneg (Q i - R i),
    M.snorm_nonneg (P i - R i), sq_nonneg (M.snorm (P i - Q i) - M.snorm (Q i - R i))]

/-- The three-term triangle inequality for a family of deviations. -/
theorem sum_snorm_sq_triangle3 {ι : Type*} (s : Finset ι) (P Q R T : ι → 𝒞) :
    ∑ o ∈ s, M.snorm (P o - T o) ^ 2
      ≤ 3 * ∑ o ∈ s, M.snorm (P o - Q o) ^ 2 + 3 * ∑ o ∈ s, M.snorm (Q o - R o) ^ 2
        + 3 * ∑ o ∈ s, M.snorm (R o - T o) ^ 2 := by
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun o _ => ?_
  have htri : M.snorm (P o - T o)
      ≤ M.snorm (P o - Q o) + (M.snorm (Q o - R o) + M.snorm (R o - T o)) := by
    rw [show P o - T o = (P o - Q o) + ((Q o - R o) + (R o - T o)) by abel]
    exact le_trans (M.snorm_add_le _ _) (add_le_add le_rfl (M.snorm_add_le _ _))
  nlinarith [M.snorm_nonneg (P o - Q o), M.snorm_nonneg (Q o - R o),
    M.snorm_nonneg (R o - T o), M.snorm_nonneg (P o - T o),
    sq_nonneg (M.snorm (P o - Q o) - M.snorm (Q o - R o)),
    sq_nonneg (M.snorm (P o - Q o) - M.snorm (R o - T o)),
    sq_nonneg (M.snorm (Q o - R o) - M.snorm (R o - T o))]

/-! ## Column contractions

`fact:add-a-proj` of the paper: a family with `∑_i F_i† F_i ≤ 1` costs nothing in front of a
deviation. The hypothesis is stated on the represented operators, where it is an inequality of
operators on `H`: a player's algebra need not be ordered in a way that proves it, while for the
elements of a POVM it holds in `B(H)` because `t² ≤ t` there. -/

/-- `∑_i π(F_i)† π(F_i) ≤ 1`: the family `F` is a contraction as a column of operators on `H`. -/
def IsColContraction {ι : Type*} [Fintype ι] (F : ι → 𝒞) : Prop :=
  ∑ i, star (M.π (F i)) * M.π (F i) ≤ 1

/-- **A column contraction costs nothing in front** (`fact:add-a-proj`): the family contributes
its index to the sum and the operator behind it is unchanged. -/
theorem sum_snorm_sq_mul_le {ι : Type*} [Fintype ι] (F : ι → 𝒞) (hF : M.IsColContraction F)
    (T : 𝒞) : ∑ i, M.snorm (F i * T) ^ 2 ≤ M.snorm T ^ 2 := by
  have key : ∀ i, M.snorm (F i * T) ^ 2
      = Op.qform (M.π T M.ψ) (star (M.π (F i)) * M.π (F i)) := by
    intro i
    unfold snorm
    rw [map_mul]
    exact Op.snorm_sq_eq_qform (M.π T M.ψ) (M.π (F i))
  rw [Finset.sum_congr rfl fun i _ => key i, ← Op.qform_sum]
  calc Op.qform (M.π T M.ψ) (∑ i, star (M.π (F i)) * M.π (F i))
      ≤ Op.qform (M.π T M.ψ) 1 := Op.qform_mono _ hF
    _ = M.snorm T ^ 2 := Op.qform_one_eq _

/-! ## An ordered algebra

When `𝒞` is a star-ordered ring, `π` is monotone (a `⋆`-homomorphism of star-ordered rings is),
so an inequality in `𝒞` is one between operators. -/

section Order

variable [PartialOrder 𝒞] [StarOrderedRing 𝒞]

/-- A nonnegative element is represented by a positive operator. -/
theorem π_nonneg {T : 𝒞} (h : 0 ≤ T) : 0 ≤ M.π T := map_nonneg M.π h

theorem qform_nonneg_of_nonneg {T : 𝒞} (h : 0 ≤ T) : 0 ≤ M.qform T :=
  M.qform_nonneg (M.π_nonneg h)

/-- **The quadratic form is monotone.** -/
theorem qform_mono {T T' : 𝒞} (h : T ≤ T') : M.qform T ≤ M.qform T' := by
  have h0 := M.qform_nonneg_of_nonneg (sub_nonneg.2 h)
  rw [M.qform_sub] at h0
  linarith

/-- An element with `T* T ≤ 1` is represented by a contraction. -/
theorem bnd_one_of_star_mul_self_le {T : 𝒞} (h : star T * T ≤ 1) : M.Bnd T 1 := by
  refine Op.bnd_one_of_star_mul_self_le ?_
  have h' := OrderHomClass.mono M.π h
  rwa [map_mul, map_star, map_one] at h'

/-- An inequality `∑ F_i* F_i ≤ 1` in `𝒞` makes `F` a column contraction. -/
theorem isColContraction_of_le {ι : Type*} [Fintype ι] {F : ι → 𝒞}
    (hF : ∑ i, star (F i) * F i ≤ 1) : M.IsColContraction F := by
  have h := OrderHomClass.mono M.π hF
  simp only [map_sum, map_mul, map_star, map_one] at h
  exact h

/-- `fact:add-a-proj` with the hypothesis in `𝒞`. -/
theorem sum_snorm_sq_mul_le_of_le {ι : Type*} [Fintype ι] (F : ι → 𝒞)
    (hF : ∑ i, star (F i) * F i ≤ 1) (T : 𝒞) :
    ∑ i, M.snorm (F i * T) ^ 2 ≤ M.snorm T ^ 2 :=
  M.sum_snorm_sq_mul_le F (M.isColContraction_of_le hF) T

/-- **A contraction in front costs nothing.** -/
theorem snorm_sq_mul_le_of_contraction {P : 𝒞} (hP : star P * P ≤ 1) (T : 𝒞) :
    M.snorm (P * T) ^ 2 ≤ M.snorm T ^ 2 := by
  have h := M.snorm_mul_le (M.bnd_one_of_star_mul_self_le hP) T
  rw [one_mul] at h
  exact pow_le_pow_left₀ (M.snorm_nonneg _) h 2

end Order

/-! ## The matrix model -/

section Matrix

open Matrix

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- **The matrix model** of a vector `v` of `ℂ^N`: matrices acting on `EuclideanSpace ℂ N`. -/
noncomputable def mat (v : N → ℂ) : StateModel (Matrix N N ℂ) where
  H := EuclideanSpace ℂ N
  ψ := WithLp.toLp 2 v
  π := (Matrix.toEuclideanCLM (n := N) (𝕜 := ℂ)).toStarAlgHom

end Matrix

end StateModel

end MIPRE

end

/- MIPRE.Foundations.OpBound -/
/-
Copyright (c) 2026 Thomas Vidick. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Vidick
-/






section

/-!
# Operator bounds on matrices, by hand

The rigidity arguments of the Pauli basis test's appendix are chains of estimates
`‖M |ψ⟩‖ ≤ …`, and the only thing they need about the operators in front is a bound
`‖M v‖ ≤ K ‖v‖`. `Bnd M K` is that bound, with the four closure properties the chains use ---
sums, products, scalars, and the two sources: a self-adjoint contraction has `Bnd M 1`, and an
isometry has `‖M v‖ = ‖v‖` on the nose.

This is the `ℓ²` operator norm, spelled as a relation instead of a number. That is deliberate.
Mathlib has the norm, through `Matrix.toEuclideanCLM` and the C*-algebra structure on
continuous linear maps, but the Loewner order on `EuclideanSpace ℂ n →L[ℂ] EuclideanSpace ℂ n`
costs enough instance search to time out the elaborator on a statement as small as
`T * T ≤ 1 → ‖T‖ ≤ 1`. The order the arguments actually need is the one on *matrices*
(`Matrix.nonneg_iff_posSemidef`, which is cheap), so the bridge here goes from a matrix
inequality straight to a vector-norm inequality and never mentions an operator norm.

**The instance of the Hilbert-space calculus.** The bound, the state norm and the quadratic
form of this file are those of the matrix state model `StateModel.mat v`
(`MIPRE/Foundations/StateModel.lean`), where matrices act on `EuclideanSpace ℂ N` through
`Matrix.toEuclideanCLM` (`bnd_iff`, `snorm_eq_mat`, `qform_eq_mat`), and their rules are proved
there once, for every represented algebra (Phase 1(b) of `planning/mipco-track.md`). The state
norm is the model's by definition, so its rules are the model's rules verbatim. What this file
adds is about matrices: the matrix order, and the Kronecker embeddings of the two factors.
-/

noncomputable section

namespace MIPRE

open Finset Matrix
open scoped ComplexOrder MatrixOrder

variable {N : Type*} [Fintype N]

/-- A vector of `N → ℂ`, as a vector of `EuclideanSpace ℂ N`. -/
def evec (v : N → ℂ) : EuclideanSpace ℂ N := WithLp.toLp 2 v

omit [Fintype N] in
@[simp] theorem evec_add (v w : N → ℂ) : evec (v + w) = evec v + evec w := rfl

omit [Fintype N] in
@[simp] theorem evec_smul (c : ℂ) (v : N → ℂ) : evec (c • v) = c • evec v := rfl

omit [Fintype N] in
@[simp] theorem evec_zero : evec (0 : N → ℂ) = 0 := rfl

omit [Fintype N] in
theorem evec_sub (v w : N → ℂ) : evec (v - w) = evec v - evec w := rfl

/-- The sesquilinear form of two matrices applied to the same vector, moved onto one side:
`⟨A v, B v⟩ = ⟨v, A† B v⟩`. -/
theorem star_mulVec_dotProduct {M : Type*} [Fintype M] (A B : Matrix M N ℂ) (v : N → ℂ) :
    star (A *ᵥ v) ⬝ᵥ (B *ᵥ v) = star v ⬝ᵥ ((Aᴴ * B) *ᵥ v) := by
  rw [Matrix.star_mulVec, ← Matrix.mulVec_mulVec, ← Matrix.dotProduct_mulVec]

theorem norm_evec_sq (v : N → ℂ) : ‖evec v‖ ^ 2 = (star v ⬝ᵥ v).re := by
  classical
  rw [evec, EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => sq_nonneg _),
    dotProduct, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : star v i * v i = ((‖v i‖ ^ 2 : ℝ) : ℂ) := by
    rw [Pi.star_apply, RCLike.star_def, RCLike.conj_mul]
    norm_cast
  rw [h, Complex.ofReal_re]

theorem norm_evec_mulVec_sq {M : Type*} [Fintype M] (A : Matrix M N ℂ) (v : N → ℂ) :
    ‖evec (A *ᵥ v)‖ ^ 2 = (star v ⬝ᵥ ((Aᴴ * A) *ᵥ v)).re := by
  rw [norm_evec_sq, star_mulVec_dotProduct]

/-- **A rectangular isometry preserves the norm.** -/
theorem norm_evec_mulVec_eq {M : Type*} [Fintype M] {A : Matrix M N ℂ} [DecidableEq N]
    (h : Aᴴ * A = 1) (v : N → ℂ) : ‖evec (A *ᵥ v)‖ = ‖evec v‖ := by
  have hsq : ‖evec (A *ᵥ v)‖ ^ 2 = ‖evec v‖ ^ 2 := by
    rw [norm_evec_mulVec_sq, h, Matrix.one_mulVec, norm_evec_sq]
  nlinarith [norm_nonneg (evec (A *ᵥ v)), norm_nonneg (evec v), hsq]

/-! ## The bound -/

/-- `‖M v‖ ≤ K ‖v‖` for every `v`: the `ℓ²` operator norm of `M` is at most `K`. -/
def Bnd (M : Matrix N N ℂ) (K : ℝ) : Prop := ∀ v : N → ℂ, ‖evec (M *ᵥ v)‖ ≤ K * ‖evec v‖

/-- **The bound is that of the matrix model**, whatever its state. -/
theorem bnd_iff [DecidableEq N] {M : Matrix N N ℂ} {K : ℝ} (w : N → ℂ) :
    Bnd M K ↔ (StateModel.mat w).Bnd M K :=
  ⟨fun h v => h (WithLp.ofLp v), fun h v => h (evec v)⟩

/-! ## The norm on a fixed state

`snorm v M = ‖M v‖`. Every estimate in a rigidity argument is a statement about this, and the
four rules below --- the triangle inequality, scalars, a bound in front, an isometry in front ---
are all of them. -/

section SNorm

variable (v : N → ℂ)

/-- `‖M v‖`, for a fixed state `v`. -/
def snorm (M : Matrix N N ℂ) : ℝ := ‖evec (M *ᵥ v)‖

/-- **The state norm is that of the matrix model**, by definition. -/
theorem snorm_eq_mat [DecidableEq N] (M : Matrix N N ℂ) :
    snorm v M = (StateModel.mat v).snorm M :=
  rfl

theorem snorm_nonneg (M : Matrix N N ℂ) : 0 ≤ snorm v M := by
  classical
  exact (StateModel.mat v).snorm_nonneg M

theorem snorm_add_le (M M' : Matrix N N ℂ) : snorm v (M + M') ≤ snorm v M + snorm v M' := by
  classical
  exact (StateModel.mat v).snorm_add_le M M'

theorem snorm_sub_le (M M' : Matrix N N ℂ) : snorm v (M - M') ≤ snorm v M + snorm v M' := by
  classical
  exact (StateModel.mat v).snorm_sub_le M M'

theorem snorm_sub_comm (M M' : Matrix N N ℂ) : snorm v (M - M') = snorm v (M' - M) := by
  classical
  exact (StateModel.mat v).snorm_sub_comm M M'

theorem snorm_smul (c : ℂ) (M : Matrix N N ℂ) : snorm v (c • M) = ‖c‖ * snorm v M := by
  classical
  exact (StateModel.mat v).snorm_smul c M

/-- A bound in front of anything. -/
theorem snorm_mul_le {M : Matrix N N ℂ} {K : ℝ} (h : Bnd M K) (M' : Matrix N N ℂ) :
    snorm v (M * M') ≤ K * snorm v M' := by
  classical
  exact (StateModel.mat v).snorm_mul_le ((bnd_iff v).1 h) M'

end SNorm

/-! ## The quadratic form -/

section QForm

variable (v : N → ℂ)

/-- `⟨v| M |v⟩`, as a real. -/
def qform (M : Matrix N N ℂ) : ℝ := (star v ⬝ᵥ (M *ᵥ v)).re

/-- **The quadratic form is that of the matrix model.** -/
theorem qform_eq_mat [DecidableEq N] (M : Matrix N N ℂ) :
    qform v M = (StateModel.mat v).qform M := by
  show (star v ⬝ᵥ (M *ᵥ v)).re = ((M *ᵥ v) ⬝ᵥ star v).re
  rw [dotProduct_comm]

theorem qform_add (M M' : Matrix N N ℂ) : qform v (M + M') = qform v M + qform v M' := by
  classical
  simp only [qform_eq_mat]
  exact (StateModel.mat v).qform_add M M'

theorem qform_sub (M M' : Matrix N N ℂ) : qform v (M - M') = qform v M - qform v M' := by
  classical
  simp only [qform_eq_mat]
  exact (StateModel.mat v).qform_sub M M'

theorem qform_smul_real (r : ℝ) (M : Matrix N N ℂ) :
    qform v ((r : ℂ) • M) = r * qform v M := by
  classical
  simp only [qform_eq_mat]
  exact (StateModel.mat v).qform_smul_real r M

theorem qform_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix N N ℂ) :
    qform v (∑ i ∈ s, f i) = ∑ i ∈ s, qform v (f i) := by
  classical
  simp only [qform_eq_mat]
  exact (StateModel.mat v).qform_sum s f

theorem qform_one [DecidableEq N] (hv : ‖evec v‖ = 1) : qform v (1 : Matrix N N ℂ) = 1 := by
  rw [qform_eq_mat]
  exact (StateModel.mat v).qform_one hv

/-- **The squared state norm is the quadratic form of `M† M`.** -/
theorem snorm_sq_eq_qform (M : Matrix N N ℂ) : snorm v M ^ 2 = qform v (Mᴴ * M) := by
  classical
  rw [qform_eq_mat]
  exact (StateModel.mat v).snorm_sq_eq_qform M

end QForm

variable [DecidableEq N]

/-- **A self-adjoint contraction is bounded by one.** The hypothesis is the *matrix*
inequality `M† M ≤ 1`, which is `Matrix.PosSemidef` of the difference. -/
theorem bnd_one_of_conjTranspose_mul_self_le {M : Matrix N N ℂ}
    (h : (Mᴴ * M) ≤ (1 : Matrix N N ℂ)) : Bnd M 1 := by
  intro v
  have hsq : ‖evec (M *ᵥ v)‖ ^ 2 ≤ ‖evec v‖ ^ 2 := by
    rw [norm_evec_mulVec_sq, norm_evec_sq]
    have hpsd : (0 : Matrix N N ℂ) ≤ 1 - Mᴴ * M := sub_nonneg.mpr h
    have hnn : (0 : ℂ) ≤ star v ⬝ᵥ (((1 : Matrix N N ℂ) - Mᴴ * M) *ᵥ v) :=
      (Matrix.nonneg_iff_posSemidef.mp hpsd).dotProduct_mulVec_nonneg v
    have hsplit : star v ⬝ᵥ (((1 : Matrix N N ℂ) - Mᴴ * M) *ᵥ v)
        = (star v ⬝ᵥ v) - star v ⬝ᵥ ((Mᴴ * M) *ᵥ v) := by
      rw [Matrix.sub_mulVec, dotProduct_sub, Matrix.one_mulVec]
    rw [hsplit] at hnn
    have := (Complex.nonneg_iff.mp hnn).1
    simp only [Complex.sub_re] at this
    linarith
  rw [one_mul]
  nlinarith [norm_nonneg (evec (M *ᵥ v)), norm_nonneg (evec v), hsq]

/-- **`X² ≤ X` for `0 ≤ X ≤ 1`**: `X - X² = X (1 - X)` is a product of commuting positive
matrices. -/
theorem mul_self_le_of_le_one {X : Matrix N N ℂ} (h0 : (0 : Matrix N N ℂ) ≤ X)
    (h1 : X ≤ (1 : Matrix N N ℂ)) : X * X ≤ X := by
  have hc : Commute X ((1 : Matrix N N ℂ) - X) := by
    show X * (1 - X) = (1 - X) * X
    noncomm_ring
  have hprod : (0 : Matrix N N ℂ) ≤ X * (1 - X) := hc.mul_nonneg h0 (sub_nonneg.mpr h1)
  have heq : X * ((1 : Matrix N N ℂ) - X) = X - X * X := by noncomm_ring
  rw [heq] at hprod
  exact sub_nonneg.mp hprod

/-- An isometry preserves the norm exactly. -/
theorem norm_evec_mulVec_of_isometry {M : Matrix N N ℂ} (h : Mᴴ * M = 1) (v : N → ℂ) :
    ‖evec (M *ᵥ v)‖ = ‖evec v‖ := by
  have hsq : ‖evec (M *ᵥ v)‖ ^ 2 = ‖evec v‖ ^ 2 := by
    rw [norm_evec_mulVec_sq, h, Matrix.one_mulVec, norm_evec_sq]
  have h1 : (0 : ℝ) ≤ ‖evec (M *ᵥ v)‖ := norm_nonneg _
  have h2 : (0 : ℝ) ≤ ‖evec v‖ := norm_nonneg _
  nlinarith [hsq]

/-! ## The bipartite structure

A soundness argument on a bipartite state works with two commuting copies of a matrix algebra
inside the one on the product space: `aOp X = X ⊗ Id` for the first factor and `bOp Y = Id ⊗ Y`
for the second. Both are ring homomorphisms, they commute with each other, and both carry a
matrix contraction to a `Bnd _ 1`, which is all the estimates need. -/

section Bipartite

-- Every lemma below mentions both factors, and matrix multiplication on the product space
-- needs all four instances; the linter's suggestion would be twenty `omit` lines that no
-- consumer benefits from, since a consumer of this section has all four.
set_option linter.unusedSectionVars false

variable {HA HB : Type*} [Fintype HA] [DecidableEq HA] [Fintype HB] [DecidableEq HB]

open Kronecker

/-- A matrix on the first factor, acting on the product space. -/
def aOp (X : Matrix HA HA ℂ) : Matrix (HA × HB) (HA × HB) ℂ := X ⊗ₖ (1 : Matrix HB HB ℂ)

/-- A matrix on the second factor, acting on the product space. -/
def bOp (Y : Matrix HB HB ℂ) : Matrix (HA × HB) (HA × HB) ℂ := (1 : Matrix HA HA ℂ) ⊗ₖ Y

@[simp] theorem aOp_one : aOp (1 : Matrix HA HA ℂ) = (1 : Matrix (HA × HB) (HA × HB) ℂ) :=
  Matrix.one_kronecker_one

@[simp] theorem bOp_one : bOp (1 : Matrix HB HB ℂ) = (1 : Matrix (HA × HB) (HA × HB) ℂ) :=
  Matrix.one_kronecker_one

theorem aOp_mul (X Y : Matrix HA HA ℂ) :
    aOp (X * Y) = (aOp X : Matrix (HA × HB) _ ℂ) * aOp Y := by
  rw [aOp, aOp, aOp, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem bOp_mul (X Y : Matrix HB HB ℂ) :
    bOp (X * Y) = (bOp X : Matrix (HA × HB) _ ℂ) * bOp Y := by
  rw [bOp, bOp, bOp, ← Matrix.mul_kronecker_mul, Matrix.one_mul]

theorem aOp_add (X Y : Matrix HA HA ℂ) :
    aOp (X + Y) = (aOp X : Matrix (HA × HB) _ ℂ) + aOp Y := Matrix.add_kronecker _ _ _

theorem bOp_add (X Y : Matrix HB HB ℂ) :
    bOp (X + Y) = (bOp X : Matrix (HA × HB) _ ℂ) + bOp Y := Matrix.kronecker_add _ _ _

theorem aOp_smul (c : ℂ) (X : Matrix HA HA ℂ) :
    aOp (c • X) = c • (aOp X : Matrix (HA × HB) _ ℂ) := Matrix.smul_kronecker _ _ _

theorem bOp_smul (c : ℂ) (X : Matrix HB HB ℂ) :
    bOp (c • X) = c • (bOp X : Matrix (HA × HB) _ ℂ) := Matrix.kronecker_smul _ _ _

theorem aOp_sub (X Y : Matrix HA HA ℂ) :
    aOp (X - Y) = (aOp X : Matrix (HA × HB) _ ℂ) - aOp Y := by
  have h : X - Y = X + (-1 : ℂ) • Y := by module
  rw [h, aOp_add, aOp_smul]
  module

theorem bOp_sub (X Y : Matrix HB HB ℂ) :
    bOp (X - Y) = (bOp X : Matrix (HA × HB) _ ℂ) - bOp Y := by
  have h : X - Y = X + (-1 : ℂ) • Y := by module
  rw [h, bOp_add, bOp_smul]
  module

theorem aOp_conjTranspose (X : Matrix HA HA ℂ) :
    (aOp X : Matrix (HA × HB) _ ℂ)ᴴ = aOp (Xᴴ) := by
  rw [aOp, aOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem bOp_conjTranspose (X : Matrix HB HB ℂ) :
    (bOp X : Matrix (HA × HB) _ ℂ)ᴴ = bOp (Xᴴ) := by
  rw [bOp, bOp, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one]

theorem aOp_sum {ι : Type*} (s : Finset ι) (f : ι → Matrix HA HA ℂ) :
    aOp (∑ i ∈ s, f i) = ∑ i ∈ s, (aOp (f i) : Matrix (HA × HB) _ ℂ) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.sum_empty, Finset.sum_empty, aOp, Matrix.zero_kronecker]
  | insert i s hi ih => rw [Finset.sum_insert hi, aOp_add, ih, Finset.sum_insert hi]

/-- **The two factors commute.** -/
theorem aOp_mul_bOp (X : Matrix HA HA ℂ) (Y : Matrix HB HB ℂ) :
    (aOp X : Matrix (HA × HB) _ ℂ) * bOp Y = bOp Y * aOp X := by
  rw [aOp, bOp, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, Matrix.one_mul,
    Matrix.mul_one, Matrix.one_mul, Matrix.mul_one]

theorem aOp_nonneg {X : Matrix HA HA ℂ} (hX : (0 : Matrix HA HA ℂ) ≤ X) :
    (0 : Matrix (HA × HB) (HA × HB) ℂ) ≤ aOp X :=
  Matrix.nonneg_iff_posSemidef.mpr
    ((Matrix.nonneg_iff_posSemidef.mp hX).kronecker (Matrix.PosSemidef.one))

theorem bOp_nonneg {Y : Matrix HB HB ℂ} (hY : (0 : Matrix HB HB ℂ) ≤ Y) :
    (0 : Matrix (HA × HB) (HA × HB) ℂ) ≤ bOp Y :=
  Matrix.nonneg_iff_posSemidef.mpr
    (Matrix.PosSemidef.one.kronecker (Matrix.nonneg_iff_posSemidef.mp hY))

/-- A contraction on the first factor is a contraction on the product space. -/
theorem bnd_aOp {X : Matrix HA HA ℂ} (h : (Xᴴ * X) ≤ (1 : Matrix HA HA ℂ)) :
    Bnd (aOp X : Matrix (HA × HB) _ ℂ) 1 := by
  refine bnd_one_of_conjTranspose_mul_self_le ?_
  rw [aOp_conjTranspose, ← aOp_mul, ← aOp_one (HA := HA) (HB := HB)]
  refine sub_nonneg.mp ?_
  rw [← aOp_sub]
  exact aOp_nonneg (sub_nonneg.mpr h)

/-- A contraction on the second factor is a contraction on the product space. -/
theorem bnd_bOp {Y : Matrix HB HB ℂ} (h : (Yᴴ * Y) ≤ (1 : Matrix HB HB ℂ)) :
    Bnd (bOp Y : Matrix (HA × HB) _ ℂ) 1 := by
  refine bnd_one_of_conjTranspose_mul_self_le ?_
  rw [bOp_conjTranspose, ← bOp_mul, ← bOp_one (HA := HA) (HB := HB)]
  refine sub_nonneg.mp ?_
  rw [← bOp_sub]
  exact bOp_nonneg (sub_nonneg.mpr h)

end Bipartite

end MIPRE

end

end


