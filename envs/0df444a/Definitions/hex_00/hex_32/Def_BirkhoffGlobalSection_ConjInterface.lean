-- Prove2me | Definitions.hex_00.hex_32.Def_BirkhoffGlobalSection_ConjInterface
-- name    : BirkhoffGlobalSection_ConjInterface
-- status  : Definition
-- author  : @arleee
-- created : 2026-12-07T09:40:39.215511+00:00
-- url     : https://prove2.me/theorems/0032d4c8-bb37-5f96-8303-33f00adbf879
-- title:
--   Interface structures for admissible spheres from rational disks
-- statement:
--   Structures used to build admissible spheres from positive elliptic rational disks in the standard contact sphere $(S^3,\xi_0)$.
--
--   1. **Centre charts** (`DiskDyn.CenterChart D`): near its elliptic point the disk $D$ is a unitary image of the standard sphere $S_0=S^3\cap\{y_3=0\}$, $D(u)=L_{D(0)}\big(m(\varphi(u))\big)$ with $m(a)=(a_0,\sqrt{1-|a|^2},a_1,0)$ and $\varphi$ an orientation-reversing chart with $\varphi(0)=0$.
--   2. **Collar data and rounding** (`Rounding.Collar`, `RoundSetup`, `RoundSetup.Params`, `RoundSetup.rounded`): tube coordinates around the transverse knot $K$ in which $D$ and $-D$ are ribbons, and the rounded positive elliptic rational disk, equal to $D$ away from a collar of $K$ and a straight ribbon near $K$.
--   3. **Planar leaf flows** (`Planar.LField`, `SourceDisk`, `DiskDyn.SmoothDiskFlow`, `LeafData`): bounded Lipschitz vector fields on $\mathbb C$ with their global flows, cut-offs of the characteristic field, source disks and the leaf exit structure.
--   4. **Exit setups** (`Exit.ExitSetup q`): a disk $D_2$ agreeing with the rounded disk near $K$, its leaf data, the boundary parametrization near $K$, and the leaf exit map $e:\mathbb R\to S^1$.
--   5. **Conjugacy data** (`Conj.ConjData q`): a Lyapunov height function, a hemisphere diffeomorphism of the open disk with inverse $\Phi$, a band diffeomorphism near $K$, and the constants of the construction.
--
--   These are the data from which the odd embedding $f$ of $S_0$ onto the rounded sphere $D_2\cup(-D_2)$ and its transverse field are built.
--
--   **Formalization Note** Points of $S^3$ are vectors in `Phase` $=\mathbb R^4$ and points of the parameter disk are in `Plane` or $\mathbb C$. The bundle contains the definitions together with the facts their bodies require; names live in sub-namespaces of `BirkhoffGlobalSection`.
-- source:
--   Baker–Etnyre, Rational linking and contact geometry, https://etnyre.math.gatech.edu/preprints/papers/ratlink.pdf, proof of Theorem 5.1 (pp. 10–13), p = 2: the characteristic foliation of the rational disk and its comparison with the standard model sphere

import Definitions.hex_e9.hex_65.Def_BirkhoffGlobalSection_EllipticRationalDisk
import Definitions.hex_b4.hex_85.Def_BirkhoffGlobalSection_SphereContact
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import Mathlib.Analysis.Calculus.FDeriv.Equiv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Analysis.Normed.Ring.Units
import Mathlib.Analysis.ODE.ExistUnique
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.Algebra.Support
import Mathlib.Topology.ClusterPt
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.ContinuousMap.Compact
import Mathlib.Topology.EMetricSpace.Lipschitz
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.Int
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.Topology.MetricSpace.Thickening
import Mathlib.Topology.Order.Compact
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.MonotoneContinuity
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Topology.Separation.Regular
import Mathlib.Topology.UnitInterval
import Definitions.hex_f0.hex_0f.Def_BirkhoffGlobalSection_AdmissibleSphere

/-!
# Interface structures for the conjugate-sphere construction

Structures of the construction of admissible spheres from positive elliptic rational disks:
centre charts, collar rounding data and the rounded disk, planar leaf flows, exit setups and
conjugacy data, with the facts their definitions require.
-/

namespace BirkhoffGlobalSection

section
-- from Scratch/FL1.lean

/-!
# Blueprint Lemma 2.0, part 1: global Picard existence for Lipschitz fields

For a jointly continuous time-dependent vector field `X` on a Banach space that is globally
Lipschitz in space (uniformly in time), the Picard series converges locally uniformly on `ℝ`
and its sum is a global solution of `y' = X t y`.
-/

open MeasureTheory intervalIntegral Set Filter Topology
open scoped Interval NNReal

namespace GlobalFlow

noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

/-- Picard iterates. -/
def pic (X : ℝ → E → E) (y₀ : E) : ℕ → ℝ → E
  | 0 => fun _ => y₀
  | n + 1 => fun t => y₀ + ∫ s in (0:ℝ)..t, X s (pic X y₀ n s)

variable {X : ℝ → E → E}

/-- The Picard sum. -/
def sol (X : ℝ → E → E) (y₀ : E) (t : ℝ) : E :=
  y₀ + ∑' n, (pic X y₀ (n + 1) t - pic X y₀ n t)

/-- The time-`t` flow map from time `0`. -/
def flow (X : ℝ → E → E) (t : ℝ) (y : E) : E := sol X y t

end

end GlobalFlow

end

section
-- from Scratch/PB8.lean

/-!
# Planar topology, part 8: flows of bounded Lipschitz planar vector fields
-/

open Set Filter Topology unitInterval Real
open scoped NNReal

namespace Planar

noncomputable section

/-- A bounded, globally Lipschitz autonomous vector field on the plane. -/
structure LField where
  X : ℂ → ℂ
  L : ℝ≥0
  lip : LipschitzWith L X
  M : ℝ
  bdd : ∀ z, ‖X z‖ ≤ M

namespace LField

variable (V : LField)

/-- The flow. -/
def Fl (t : ℝ) (z : ℂ) : ℂ := GlobalFlow.flow (fun _ => V.X) t z

end LField

end

end Planar

end

section
-- from Scratch/PB15.lean

/-!
# Planar topology, part 15: dynamics of a source disk

Let `V` have a source at `0` (`⟨X y, y⟩ ≥ c|y|²` for `|y| ≤ r₀`), point outward on the unit circle,
vanish nowhere on `r₀ ≤ |y| ≤ 1`, and have no periodic orbit in the punctured open unit disk.
Then every forward orbit from the punctured closed disk leaves the open disk, and every backward
orbit from the closed disk enters the ball of radius `r₀`.
-/

open Set Filter Topology unitInterval Real

namespace Planar

noncomputable section

/-- Euclidean inner product on `ℂ`. -/
def ip (a b : ℂ) : ℝ := a.re * b.re + a.im * b.im

namespace LField

variable (V : LField)

/-- The hypotheses of a source disk of radius `R`. -/
structure SourceDisk (V : LField) where
  R : ℝ
  r₀ : ℝ
  c : ℝ
  hr₀ : 0 < r₀
  hr₀1 : r₀ < R
  hc : 0 < c
  src : ∀ y, ‖y‖ ≤ r₀ → c * ‖y‖ ^ 2 ≤ ip (V.X y) y
  out : ∀ y, ‖y‖ = R → 0 < ip (V.X y) y
  nz : ∀ y, r₀ ≤ ‖y‖ → ‖y‖ ≤ R → V.X y ≠ 0
  noper : ∀ y, 0 < ‖y‖ → ‖y‖ < R → ∀ P > 0, V.Fl P y ≠ y

variable {V}

end LField

end

end Planar

end

section
-- from Scratch/SF3.lean

/-!
# Blueprint Lemma 2.0c, part 1: smooth clamps and Lipschitz bounds

* `clampF a b` is a smooth bounded function equal to the identity on `[a, b]`.
* A jointly smooth field with compact support in space, with time fed through a smooth clamp,
  is globally Lipschitz in space.
-/

open Set Filter Topology
open scoped ContDiff NNReal

namespace SmoothFlow

noncomputable section

local notation "sT" => Real.smoothTransition

/-- Smooth bump: `1` on `[a, b]`, `0` outside `[a - 1, b + 1]`. -/
def bump (a b : ℝ) (u : ℝ) : ℝ := sT (u - a + 1) * sT (b + 1 - u)

lemma bump_contDiff (a b : ℝ) : ContDiff ℝ ∞ (bump a b) := by
  unfold bump
  have h : ContDiff ℝ ∞ sT := Real.smoothTransition.contDiff
  exact (h.comp (contDiff_id.sub contDiff_const |>.add contDiff_const)).mul
    (h.comp (contDiff_const.sub contDiff_id))

lemma bump_eq_one {a b u : ℝ} (hu : u ∈ Icc a b) : bump a b u = 1 := by
  simp only [bump]
  rw [Real.smoothTransition.one_of_one_le (by linarith [hu.1]),
    Real.smoothTransition.one_of_one_le (by linarith [hu.2]), mul_one]

lemma bump_eq_zero_of_le {a b u : ℝ} (hu : u ≤ a - 1) : bump a b u = 0 := by
  simp only [bump]; rw [Real.smoothTransition.zero_of_nonpos (x := u - a + 1) (by linarith), zero_mul]

section Lip

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

end Lip

end

end SmoothFlow

end

section
-- from Scratch/SF7.lean

/-!
# Blueprint Lemma 2.0e: sphere-tangent fields on `Phase`

From a field `W` that is smooth on the shell `1/2 ≤ |y|² ≤ 3/2`, we build the compactly supported
field `X t y = χ(|y|²) · P_y (W t y)` (`P_y` the orthogonal projection onto `y^⊥`), which is
everywhere orthogonal to `y`. Its flow preserves every round sphere, tangent vectors and (for odd
`W`) commutes with the antipodal map. If `W` is tangent along `S³`, then `X = W` on `S³`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

lemma nrm_eq (y : Phase) : nrm y = zNormSq y + wNormSq y := by
  simp only [nrm, phaseDot, zNormSq, wNormSq]; ring

lemma mem_sphere_iff (y : Phase) : y ∈ unitThreeSphere ↔ nrm y = 1 := by
  rw [nrm_eq]; rfl

lemma nrm_contDiff : ContDiff ℝ ∞ nrm := by
  unfold nrm phaseDot; fun_prop

lemma nrm_nonneg (y : Phase) : 0 ≤ nrm y := by
  simp only [nrm, phaseDot]
  nlinarith [mul_self_nonneg (y 0), mul_self_nonneg (y 1), mul_self_nonneg (y 2),
    mul_self_nonneg (y 3)]

lemma phaseDot_smul_right (y w : Phase) (c : ℝ) : phaseDot y (c • w) = c * phaseDot y w := by
  simp only [phaseDot, Pi.smul_apply, smul_eq_mul]; ring

variable {W : ℝ → Phase → Phase}

/-! ### Flows of fields orthogonal to the position vector -/

/-- `2 ⟨y, ·⟩`, the derivative of `nrm`. -/
lemma nrm_hasDerivAt_comp {c : ℝ → Phase} {c' : Phase} {t : ℝ} (hc : HasDerivAt c c' t) :
    HasDerivAt (fun s => nrm (c s)) (2 * phaseDot (c t) c') t := by
  have hi : ∀ i, HasDerivAt (fun s => c s i) (c' i) t := fun i => (hasDerivAt_pi.1 hc) i
  have := (((hi 0).mul (hi 0)).add ((hi 1).mul (hi 1))).add ((hi 2).mul (hi 2)) |>.add
    ((hi 3).mul (hi 3))
  have e2 : c' 0 * c t 0 + c t 0 * c' 0 + (c' 1 * c t 1 + c t 1 * c' 1) +
      (c' 2 * c t 2 + c t 2 * c' 2) + (c' 3 * c t 3 + c t 3 * c' 3) = 2 * phaseDot (c t) c' := by
    simp only [phaseDot]; ring
  rw [e2] at this
  exact this

variable {X : ℝ → Phase → Phase} {R : ℝ}

end

end SphereFlow

end

section
-- from Scratch/SF8.lean

/-!
# Equivariant sphere contactomorphisms: group structure and flows

* Tangent vectors of `S³` are velocities of curves in `S³`.
* `escRefl`, `escComp`, `escSymm`: identity, composition and inverse.
* `escOfFlow`: the time-one map of a compactly supported, position-orthogonal, odd field whose
  flow is contact on `S³` is an `EquivariantSphereContactomorphism`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-! ### Curves in the sphere -/

lemma nrm_smul (c : ℝ) (z : Phase) : nrm (c • z) = c ^ 2 * nrm z := by
  simp only [nrm, phaseDot, Pi.smul_apply, smul_eq_mul]; ring

lemma nrm_neg (z : Phase) : nrm (-z) = nrm z := by
  simp only [nrm, phaseDot, Pi.neg_apply]; ring

lemma nrm_add_smul (y v : Phase) (s : ℝ) (h : phaseDot y v = 0) :
    nrm (y + s • v) = nrm y + s ^ 2 * nrm v := by
  simp only [nrm, phaseDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  linear_combination (2 * s) * h

/-! ### Group structure -/

/-! ### Flows -/

variable {X : ℝ → Phase → Phase} {R : ℝ}

end

end SphereFlow

end

section
-- from Scratch/SF9.lean

/-!
# Contact criterion for flows on `S³`

If a compactly supported, position-orthogonal field `X` satisfies, at sphere points and for
tangent vectors `w`, the infinitesimal identity

  `λ_{X(t,z)}(w) + λ_z(DX_t(z) w) = μ(t,z) · λ_z(w)`

(the coordinate form of `L_X λ = μ λ`), then its time-one map is contact on `S³`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- The radial contact form as a bilinear map. -/
def lamLin : Phase →ₗ[ℝ] Phase →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun y w => phaseRadialContact y w)
    (fun a b w => by simp only [phaseRadialContact, phaseSymplecticForm, Pi.add_apply]; ring)
    (fun c a w => by
      simp only [phaseRadialContact, phaseSymplecticForm, Pi.smul_apply, smul_eq_mul]; ring)
    (fun y a b => by simp only [phaseRadialContact, phaseSymplecticForm, Pi.add_apply]; ring)
    (fun c y a => by
      simp only [phaseRadialContact, phaseSymplecticForm, Pi.smul_apply, smul_eq_mul]; ring)

def lamL : Phase →L[ℝ] Phase →L[ℝ] ℝ :=
  LinearMap.toContinuousLinearMap
    ((LinearMap.toContinuousLinearMap : (Phase →ₗ[ℝ] ℝ) ≃ₗ[ℝ] (Phase →L[ℝ] ℝ)).toLinearMap ∘ₗ
      lamLin)

lemma lamL_apply (y w : Phase) : lamL y w = phaseRadialContact y w := rfl

variable {X : ℝ → Phase → Phase} {R : ℝ}

end

end SphereFlow

end

section
-- from Scratch/SF10.lean

/-!
# Contact Hamiltonian flows on `S³`

For a jointly smooth time-dependent Hamiltonian `H`, the field

  `X_H = -J ∇H - (2H - ⟨y, ∇H⟩) J y - ⟨∇H, J y⟩ y`

is tangent to `S³`, satisfies `λ(X_H) = H` there, and `L_{X_H} λ = μ λ` with
`μ = -2 ⟨∇H, J y⟩`. After the shell extension of SF7, its time-one map is an
`EquivariantSphereContactomorphism` whenever `H` is even in `y`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- The complex structure with `ω(a, b) = ⟨J a, b⟩`. -/
def Jm (v : Phase) : Phase := ![-v 2, -v 3, v 0, v 1]

lemma omega_eq (a b : Phase) : phaseSymplecticForm a b = phaseDot (Jm a) b := by
  simp only [phaseSymplecticForm, phaseDot, Jm]
  simp [Matrix.cons_val]; ring

lemma lam_eq (a b : Phase) : phaseRadialContact a b = -phaseDot (Jm a) b / 2 := by
  rw [phaseRadialContact, omega_eq]

lemma Jm_apply (v : Phase) : Jm v 0 = -v 2 ∧ Jm v 1 = -v 3 ∧ Jm v 2 = v 0 ∧ Jm v 3 = v 1 := by
  simp [Jm]

lemma phaseDot_add_right (y w w' : Phase) : phaseDot y (w + w') = phaseDot y w + phaseDot y w' := by
  simp only [phaseDot, Pi.add_apply]; ring

/-! ### Gradients -/

/-! ### The Hamiltonian field -/

variable {H : ℝ → Phase → ℝ}

/-! ### The contactomorphism -/

end

end SphereFlow

end

section
-- from Scratch/SF11.lean

/-!
# Gray stability, part 1: the pointwise linear algebra

At `y ∈ S³` we use the orthonormal tangent frame `e₁ = J y`, `e₂ = K y`, `e₃ = L y`
(three anticommuting complex structures). For a covector `A = α_t(y)`, its time derivative
`Ad = ∂_t α_t(y)` and its spatial derivative `B = D_y α_t(y)` (a bilinear form) put

* `a_i = A e_i`, `d_i = Ad e_i`,
* `o₁ = dα(e₂,e₃)`, `o₂ = dα(e₃,e₁)`, `o₃ = dα(e₁,e₂)` where `dα(u,v) = B u v - B v u`,
* `κ = a · o` (nonzero iff `α_t` is contact at `y`),
* `x = (a × d) / κ`, `μ = (d · o) / κ`, `X = Σ x_i e_i`.

Then `X ⊥ y`, `A X = 0`, and `Ad w + dα(X, w) = μ · A w` for every `w ⊥ y`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

/-- Second complex structure. -/
def Km (v : Phase) : Phase := ![-v 1, v 0, v 3, -v 2]

/-- Third complex structure `L = J K`. -/
def Lm (v : Phase) : Phase := ![-v 3, v 2, -v 1, v 0]

lemma Km_apply (v : Phase) : Km v 0 = -v 1 ∧ Km v 1 = v 0 ∧ Km v 2 = v 3 ∧ Km v 3 = -v 2 := by
  simp [Km]

lemma Lm_apply (v : Phase) : Lm v 0 = -v 3 ∧ Lm v 1 = v 2 ∧ Lm v 2 = -v 1 ∧ Lm v 3 = v 0 := by
  simp [Lm]

lemma Km_neg (v : Phase) : Km (-v) = -Km v := by ext i; fin_cases i <;> simp [Km]
lemma Lm_neg (v : Phase) : Lm (-v) = -Lm v := by ext i; fin_cases i <;> simp [Lm]

lemma Km_contDiff : ContDiff ℝ ∞ Km := by
  unfold Km; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop

lemma Lm_contDiff : ContDiff ℝ ∞ Lm := by
  unfold Lm; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop

lemma frame_perp (y : Phase) :
    phaseDot y (Jm y) = 0 ∧ phaseDot y (Km y) = 0 ∧ phaseDot y (Lm y) = 0 := by
  obtain ⟨j0, j1, j2, j3⟩ := Jm_apply y
  obtain ⟨k0, k1, k2, k3⟩ := Km_apply y
  obtain ⟨l0, l1, l2, l3⟩ := Lm_apply y
  refine ⟨?_, ?_, ?_⟩ <;> simp only [phaseDot, j0, j1, j2, j3, k0, k1, k2, k3, l0, l1, l2, l3] <;>
    ring

/-! ### The Gray data -/

structure GrayIn where
  A : Phase →L[ℝ] ℝ
  Ad : Phase →L[ℝ] ℝ
  B : Phase →L[ℝ] Phase →L[ℝ] ℝ

namespace GrayIn

variable (g : GrayIn) (y : Phase)

end GrayIn

end

end SphereFlow

end

section
-- from Scratch/SF12.lean

/-!
# Gray stability on `S³` (Blueprint Lemma 2.2, global form)

Let `α : ℝ × Phase → Phase →L ℝ` be a smooth family of ambient 1-forms whose restrictions to
`S³` are contact for every `t` (`κ ≠ 0`) and which are odd in `y`. Then the time-one map `φ` of
the (shell-extended, radially projected) Gray field satisfies, for `y ∈ S³` and `v ⊥ y`,

  `α₁(φ y)(Dφ v) = f(y) · α₀(y)(v)` with `f(y) > 0`,

and `φ` commutes with the antipodal map and preserves `S³`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable (α : ℝ × Phase → (Phase →L[ℝ] ℝ))

/-! ### Radial projection -/

lemma ν_of_sphere {y : Phase} (hy : y ∈ unitThreeSphere) : ν y = y := by
  rw [mem_sphere_iff] at hy; simp [ν, hy]

lemma ν_mem {y : Phase} (hy : nrm y ≠ 0) : ν y ∈ unitThreeSphere := by
  rw [mem_sphere_iff, ν, nrm_smul, inv_pow, Real.sq_sqrt (nrm_nonneg y), inv_mul_cancel₀ hy]

lemma ν_neg (y : Phase) : ν (-y) = -ν y := by simp [ν, nrm_neg]

lemma ν_contDiffAt {y : Phase} (hy : nrm y ≠ 0) : ContDiffAt ℝ ∞ ν y := by
  have hpos : 0 < nrm y := lt_of_le_of_ne (nrm_nonneg y) (Ne.symm hy)
  have hs : ContDiffAt ℝ ∞ (fun z => Real.sqrt (nrm z)) y :=
    nrm_contDiff.contDiffAt.sqrt hy
  exact (hs.inv (Real.sqrt_pos.2 hpos).ne').smul contDiffAt_id

/-! ### Smoothness of the Gray vector -/

variable {α}

section smooth

variable (hα : ContDiff ℝ ∞ α)
include hα

end smooth

/-! ### Equivariance -/

end

end SphereFlow

end

section
-- from Scratch/SF15.lean

/-!
# Embeddings near compact sets

* `injOn_nhds_of_compact`: a continuous map that is injective on a compact set and locally
  injective near it is injective on a neighbourhood.
* `embedding_near_compact`: a smooth self-map of a finite-dimensional space with invertible
  derivative along a compact set `C`, injective on `C`, restricts to a diffeomorphism from an open
  neighbourhood `U` of `C` onto the open set `F '' U`, with a smooth inverse.
-/

open Set Filter Topology
open scoped ContDiff

namespace Embed

section Topo

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [T2Space Y]

theorem injOn_nhds_of_compact {f : X → Y} (hf : Continuous f) {C : Set X} (hC : IsCompact C)
    (hinj : InjOn f C) (hloc : ∀ c ∈ C, ∃ U ∈ 𝓝 c, InjOn f U) :
    ∃ U : Set X, IsOpen U ∧ C ⊆ U ∧ InjOn f U := by
  set W : Set (X × X) := {p | p.1 = p.2 ∨ f p.1 ≠ f p.2}
  have hW : W ∈ 𝓝ˢ (C ×ˢ C) := by
    rw [mem_nhdsSet_iff_forall]
    rintro ⟨a, b⟩ ⟨ha, hb⟩
    by_cases hab : a = b
    · subst hab
      obtain ⟨U, hU, hUi⟩ := hloc a ha
      filter_upwards [prod_mem_nhds hU hU] with p hp
      by_cases h : f p.1 = f p.2
      · exact Or.inl (hUi hp.1 hp.2 h)
      · exact Or.inr h
    · have hne : f a ≠ f b := fun h => hab (hinj ha hb h)
      have ho : IsOpen {p : X × X | f p.1 ≠ f p.2} :=
        isOpen_ne_fun (hf.comp continuous_fst) (hf.comp continuous_snd)
      filter_upwards [ho.mem_nhds hne] with p hp
      exact Or.inr hp
  rw [hC.nhdsSet_prod_eq hC] at hW
  obtain ⟨U, hU, hUW⟩ := Filter.mem_prod_self_iff.1 hW
  refine ⟨interior U, isOpen_interior, ?_, fun x hx y hy hxy => ?_⟩
  · exact subset_interior_iff_mem_nhdsSet.2 hU
  · have hmem : (x, y) ∈ U ×ˢ U := ⟨interior_subset hx, interior_subset hy⟩
    rcases hUW hmem with h | h
    · exact h
    · exact absurd hxy h

end Topo

section Diff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- The set of points with invertible derivative is open. -/
lemma isOpen_invertible {F : E → E} (hF : ContDiff ℝ 1 F) :
    IsOpen {x | ∃ e : E ≃L[ℝ] E, fderiv ℝ F x = (e : E →L[ℝ] E)} := by
  have h1 : IsOpen (range ((↑) : (E ≃L[ℝ] E) → E →L[ℝ] E)) := ContinuousLinearEquiv.isOpen
  have h2 := h1.preimage (hF.continuous_fderiv (by norm_num))
  convert h2 using 1
  ext x; simp [eq_comm]

theorem embedding_near_compact {F : E → E} (hF : ContDiff ℝ ∞ F) {C : Set E} (hC : IsCompact C)
    (hinj : InjOn F C) (hinv : ∀ c ∈ C, ∃ e : E ≃L[ℝ] E, fderiv ℝ F c = (e : E →L[ℝ] E)) :
    ∃ U : Set E, IsOpen U ∧ C ⊆ U ∧ InjOn F U ∧ IsOpen (F '' U) ∧ ∃ g : E → E,
      (∀ x ∈ U, g (F x) = x) ∧ (∀ y ∈ F '' U, ContDiffAt ℝ ∞ g y) := by
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  have hF1 : ContDiff ℝ 1 F := hF.of_le (by exact_mod_cast le_top)
  set Wv := {x | ∃ e : E ≃L[ℝ] E, fderiv ℝ F x = (e : E →L[ℝ] E)}
  have hWv : IsOpen Wv := isOpen_invertible hF1
  have hdiff : ∀ x, HasFDerivAt F (fderiv ℝ F x) x := fun x =>
    (hF.differentiable (by simp) x).hasFDerivAt
  -- local homeomorphisms at points of `Wv`
  have hloc : ∀ x ∈ Wv, ∃ e : E ≃L[ℝ] E, HasFDerivAt F (e : E →L[ℝ] E) x := by
    rintro x ⟨e, he⟩; exact ⟨e, he ▸ hdiff x⟩
  obtain ⟨U₀, hU₀, hCU₀, hU₀i⟩ := injOn_nhds_of_compact hF.continuous hC hinj (fun c hc => by
    obtain ⟨e, he⟩ := hloc c (hinv c hc)
    set P := hF.contDiffAt.toOpenPartialHomeomorph F he hn
    exact ⟨P.source, P.open_source.mem_nhds (hF.contDiffAt.mem_toOpenPartialHomeomorph_source he hn),
      P.injOn⟩)
  set U := U₀ ∩ Wv
  have hUo : IsOpen U := hU₀.inter hWv
  have hCU : C ⊆ U := fun c hc => ⟨hCU₀ hc, hinv c hc⟩
  have hUi : InjOn F U := hU₀i.mono inter_subset_left
  -- image neighbourhoods
  have himg : ∀ x ∈ U, ∃ e : E ≃L[ℝ] E, ∃ hf' : HasFDerivAt F (e : E →L[ℝ] E) x,
      F '' (U ∩ (hF.contDiffAt.toOpenPartialHomeomorph F hf' hn).source) ∈ 𝓝 (F x) := by
    intro x hx
    obtain ⟨e, he⟩ := hloc x hx.2
    refine ⟨e, he, ?_⟩
    set P := hF.contDiffAt.toOpenPartialHomeomorph F he hn
    have hxs : x ∈ P.source := hF.contDiffAt.mem_toOpenPartialHomeomorph_source he hn
    have hopen : IsOpen (P '' (U ∩ P.source)) :=
      P.isOpen_image_of_subset_source (hUo.inter P.open_source) inter_subset_right
    exact hopen.mem_nhds ⟨x, ⟨hx, hxs⟩, rfl⟩
  have hFUo : IsOpen (F '' U) := by
    rw [isOpen_iff_mem_nhds]
    rintro _ ⟨x, hx, rfl⟩
    obtain ⟨e, he, hmem⟩ := himg x hx
    exact mem_of_superset hmem (image_mono inter_subset_left)
  classical
  set g : E → E := fun y => if h : ∃ x ∈ U, F x = y then h.choose else 0
  have hg : ∀ x ∈ U, g (F x) = x := by
    intro x hx
    have h : ∃ x' ∈ U, F x' = F x := ⟨x, hx, rfl⟩
    simp only [g, dif_pos h]
    exact hUi h.choose_spec.1 hx h.choose_spec.2
  refine ⟨U, hUo, hCU, hUi, hFUo, g, hg, ?_⟩
  rintro _ ⟨x, hx, rfl⟩
  obtain ⟨e, he, hmem⟩ := himg x hx
  set P := hF.contDiffAt.toOpenPartialHomeomorph F he hn
  have hsmooth := hF.contDiffAt.to_localInverse he hn
  refine hsmooth.congr_of_eventuallyEq ?_
  filter_upwards [hmem] with y hy
  obtain ⟨x', ⟨hx'U, hx's⟩, rfl⟩ := hy
  rw [hg x' hx'U]
  show x' = P.symm (P x')
  rw [P.left_inv hx's]

end Diff

end Embed

end

section
-- from Scratch/SF17.lean

/-!
# Tubular maps of transverse knots (Blueprint Lemma 2.1, part 1)

A parametrized knot `γ : Plane → Phase` (on the unit circle) gets the tubular map

  `Tm γ q = |p| · ν(γ̂(p) + q₂ K γ̂(p) + q₃ L γ̂(p))`,  `p = (q₀, q₁)`, `γ̂(p) = γ(p/|p|)`,

whose normal frame `(K γ, L γ)` spans the contact plane `ξ` along `γ`. We prove smoothness off
`p = 0`, the norm identity `|Tm γ q|² = |p|²`, antipodal symmetry, and introduce the globally
smooth cut-off version `Tc`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- A parametrized, antipodally symmetric, positively transverse knot on `S³`. -/
structure TKnot (γ : Plane → Phase) : Prop where
  smooth : ∀ u ∈ unitCircle, ContDiffAt ℝ ∞ γ u
  sphere : ∀ u ∈ unitCircle, γ u ∈ unitThreeSphere
  inj : Set.InjOn γ unitCircle
  odd : ∀ u ∈ unitCircle, γ (-u) = -γ u
  pos : ∀ u ∈ unitCircle, 0 < phaseRadialContact (γ u) (fderiv ℝ γ u (circleTangent u))

/-- The planar part of a parameter. -/
def pP (q : Phase) : Plane := ![q 0, q 1]
def rr (q : Phase) : ℝ := Real.sqrt (planeNormSq (pP q))
def uu (q : Phase) : Plane := (rr q)⁻¹ • pP q
def gh (γ : Plane → Phase) (q : Phase) : Phase := γ (uu q)

/-- The tubular map. -/
def Tm (γ : Plane → Phase) (q : Phase) : Phase :=
  rr q • ν (gh γ q + q 2 • Km (gh γ q) + q 3 • Lm (gh γ q))

/-- Parameter of a knot point. -/
def qOf (u : Plane) : Phase := ![u 0, u 1, 0, 0]

/-- The antipodal symmetry of the parameter space. -/
def σq (q : Phase) : Phase := ![-q 0, -q 1, q 2, q 3]

lemma pP_qOf (u : Plane) : pP (qOf u) = u := by
  ext i; fin_cases i <;> simp [pP, qOf]

lemma planeNormSq_nonneg (u : Plane) : 0 ≤ planeNormSq u := by
  unfold planeNormSq; positivity

lemma planeNormSq_smul (c : ℝ) (u : Plane) : planeNormSq (c • u) = c ^ 2 * planeNormSq u := by
  simp only [planeNormSq, Pi.smul_apply, smul_eq_mul]; ring

lemma pP_contDiff : ContDiff ℝ ∞ pP := by
  unfold pP; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop

lemma planeNormSq_contDiff : ContDiff ℝ ∞ planeNormSq := by
  unfold planeNormSq; fun_prop

lemma uu_mem {q : Phase} (hq : planeNormSq (pP q) ≠ 0) : uu q ∈ unitCircle := by
  show planeNormSq (uu q) = 1
  rw [uu, planeNormSq_smul, rr, inv_pow, Real.sq_sqrt (planeNormSq_nonneg _),
    inv_mul_cancel₀ hq]

lemma rr_contDiffAt {q : Phase} (hq : planeNormSq (pP q) ≠ 0) : ContDiffAt ℝ ∞ rr q :=
  ((planeNormSq_contDiff.comp pP_contDiff).contDiffAt).sqrt hq

lemma rr_pos {q : Phase} (hq : planeNormSq (pP q) ≠ 0) : 0 < rr q :=
  Real.sqrt_pos.2 (lt_of_le_of_ne (planeNormSq_nonneg _) (Ne.symm hq))

lemma uu_contDiffAt {q : Phase} (hq : planeNormSq (pP q) ≠ 0) : ContDiffAt ℝ ∞ uu q :=
  ((rr_contDiffAt hq).inv (rr_pos hq).ne').smul pP_contDiff.contDiffAt

variable {γ : Plane → Phase}

lemma gh_contDiffAt (hγ : TKnot γ) {q : Phase} (hq : planeNormSq (pP q) ≠ 0) :
    ContDiffAt ℝ ∞ (gh γ) q :=
  (hγ.smooth _ (uu_mem hq)).comp q (uu_contDiffAt hq)

/-- The frame combination has the expected norm. -/
lemma nrm_frame_comb (z : Phase) (a b : ℝ) :
    nrm (z + a • Km z + b • Lm z) = (1 + a ^ 2 + b ^ 2) * nrm z := by
  obtain ⟨k0, k1, k2, k3⟩ := Km_apply z
  obtain ⟨l0, l1, l2, l3⟩ := Lm_apply z
  simp only [nrm, phaseDot, Pi.add_apply, Pi.smul_apply, smul_eq_mul, k0, k1, k2, k3, l0, l1, l2,
    l3]
  ring

lemma gh_nrm (hγ : TKnot γ) {q : Phase} (hq : planeNormSq (pP q) ≠ 0) : nrm (gh γ q) = 1 :=
  (mem_sphere_iff _).1 (hγ.sphere _ (uu_mem hq))

lemma arg_nrm_ne (hγ : TKnot γ) {q : Phase} (hq : planeNormSq (pP q) ≠ 0) :
    nrm (gh γ q + q 2 • Km (gh γ q) + q 3 • Lm (gh γ q)) ≠ 0 := by
  rw [nrm_frame_comb, gh_nrm hγ hq]; positivity

lemma Tm_contDiffAt (hγ : TKnot γ) {q : Phase} (hq : planeNormSq (pP q) ≠ 0) :
    ContDiffAt ℝ ∞ (Tm γ) q := by
  have hg := gh_contDiffAt hγ hq
  have h2 : ContDiffAt ℝ ∞ (fun q : Phase => q 2) q := (contDiff_apply ℝ ℝ (2 : Fin 4)).contDiffAt
  have h3 : ContDiffAt ℝ ∞ (fun q : Phase => q 3) q := (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt
  have harg : ContDiffAt ℝ ∞ (fun q => gh γ q + q 2 • Km (gh γ q) + q 3 • Lm (gh γ q)) q :=
    (hg.add (h2.smul (Km_contDiff.contDiffAt.comp q hg))).add
      (h3.smul (Lm_contDiff.contDiffAt.comp q hg))
  exact (rr_contDiffAt hq).smul (ContDiffAt.comp (g := ν) q (ν_contDiffAt (arg_nrm_ne hγ hq)) harg)

lemma Tm_nrm (hγ : TKnot γ) {q : Phase} (hq : planeNormSq (pP q) ≠ 0) :
    nrm (Tm γ q) = planeNormSq (pP q) := by
  rw [Tm, nrm_smul, (mem_sphere_iff _).1 (ν_mem (arg_nrm_ne hγ hq)), mul_one, rr,
    Real.sq_sqrt (planeNormSq_nonneg _)]

lemma uu_qOf {u : Plane} (hu : u ∈ unitCircle) : uu (qOf u) = u := by
  have h : planeNormSq u = 1 := hu
  simp [uu, rr, pP_qOf, h]

lemma Tm_qOf (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) : Tm γ (qOf u) = γ u := by
  have h : planeNormSq u = 1 := hu
  have hγu := hγ.sphere u hu
  have hr : rr (qOf u) = 1 := by simp only [rr, pP_qOf, h, Real.sqrt_one]
  simp only [Tm, gh, uu_qOf hu, hr, one_smul]
  have h2 : qOf u 2 = 0 := by simp [qOf]
  have h3 : qOf u 3 = 0 := by simp [qOf]
  rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero, ν_of_sphere hγu]

lemma pP_σq (q : Phase) : pP (σq q) = -pP q := by
  ext i; fin_cases i <;> simp [pP, σq]

lemma planeNormSq_neg (u : Plane) : planeNormSq (-u) = planeNormSq u := by
  simp [planeNormSq]

lemma Tm_σq (hγ : TKnot γ) {q : Phase} (hq : planeNormSq (pP q) ≠ 0) :
    Tm γ (σq q) = -Tm γ q := by
  have hr : rr (σq q) = rr q := by simp [rr, pP_σq, planeNormSq_neg]
  have hu : uu (σq q) = -uu q := by simp [uu, hr, pP_σq]
  have hg : gh γ (σq q) = -gh γ q := by
    simp only [gh, hu]; exact hγ.odd _ (uu_mem hq)
  have h2 : σq q 2 = q 2 := by simp [σq]
  have h3 : σq q 3 = q 3 := by simp [σq]
  rw [Tm, Tm, hr, hg, h2, h3, Km_neg, Lm_neg, smul_neg, smul_neg]
  rw [show -gh γ q + -(q 2 • Km (gh γ q)) + -(q 3 • Lm (gh γ q)) =
    -(gh γ q + q 2 • Km (gh γ q) + q 3 • Lm (gh γ q)) by abel, ν_neg, smul_neg]

lemma σq_σq (q : Phase) : σq (σq q) = q := by
  ext i; fin_cases i <;> simp [σq]

lemma σq_continuous : Continuous σq := by
  unfold σq; refine continuous_pi fun i => ?_; fin_cases i <;> simp <;> fun_prop

lemma σq_qOf (u : Plane) : σq (qOf u) = qOf (-u) := by
  ext i; fin_cases i <;> simp [σq, qOf]

/-! ### The globally smooth cut-off -/

/-- Cut-off: `1` for `|p|² ∈ [3/4, 5/4]`, `0` for `|p|² ≤ 1/2` or `≥ 3/2`. -/
def χc (s : ℝ) : ℝ := bump 3 5 (4 * s)

lemma χc_contDiff : ContDiff ℝ ∞ χc := (bump_contDiff 3 5).comp (contDiff_const.mul contDiff_id)

lemma χc_one {s : ℝ} (h : s ∈ Icc (3/4 : ℝ) (5/4)) : χc s = 1 :=
  bump_eq_one ⟨by linarith [h.1], by linarith [h.2]⟩

lemma χc_low {s : ℝ} (h : s ≤ 1 / 2) : χc s = 0 := bump_eq_zero_of_le (by linarith)

/-- The cut-off tubular map. -/
def Tc (γ : Plane → Phase) (q : Phase) : Phase := χc (planeNormSq (pP q)) • Tm γ q

lemma Tc_contDiff (hγ : TKnot γ) : ContDiff ℝ ∞ (Tc γ) := by
  refine contDiff_iff_contDiffAt.2 fun q => ?_
  have hn : Continuous fun q : Phase => planeNormSq (pP q) :=
    (planeNormSq_contDiff.comp pP_contDiff).continuous
  rcases lt_or_ge (planeNormSq (pP q)) (1/2) with h | h
  · have hev : Tc γ =ᶠ[𝓝 q] fun _ => 0 := by
      filter_upwards [(isOpen_lt hn continuous_const).mem_nhds h] with q' hq'
      simp [Tc, χc_low (le_of_lt hq')]
    exact contDiffAt_const.congr_of_eventuallyEq hev
  have hq : planeNormSq (pP q) ≠ 0 := by intro h0; rw [h0] at h; norm_num at h
  exact ((χc_contDiff.comp (planeNormSq_contDiff.comp pP_contDiff)).contDiffAt).smul
    (Tm_contDiffAt hγ hq)

lemma Tc_eventuallyEq {q : Phase} (hq : planeNormSq (pP q) ∈ Ioo (3/4 : ℝ) (5/4)) :
    Tc γ =ᶠ[𝓝 q] Tm γ := by
  have hn : Continuous fun q : Phase => planeNormSq (pP q) :=
    (planeNormSq_contDiff.comp pP_contDiff).continuous
  filter_upwards [(isOpen_Ioo.preimage hn).mem_nhds hq] with q' hq'
  simp only [Tc, χc_one ⟨hq'.1.le, hq'.2.le⟩, one_smul]

end

end SphereFlow

end

section
-- from Scratch/SF18.lean

/-!
# Tubular maps of transverse knots (Blueprint Lemma 2.1, part 2): derivatives along the knot

At `qOf u` the derivative of `Tm γ` sends

* `qOf u ↦ γ u`, `qOf (circleTangent u) ↦ γ'(u)`, `e₂ ↦ K γ u`, `e₃ ↦ L γ u`,

and is invertible (positive transversality). Hence `Tc γ` is a diffeomorphism from a neighbourhood
of the core circle onto a neighbourhood of the knot.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable {γ : Plane → Phase}

/-- Derivative of `ν` along a tangent line at a sphere point. -/
lemma ν_line {y v : Phase} (hy : nrm y = 1) (hv : phaseDot y v = 0) :
    HasDerivAt (fun s : ℝ => ν (y + s • v)) v 0 := by
  set n : ℝ → ℝ := fun s => nrm (y + s • v)
  have hn : ∀ s, n s = 1 + s ^ 2 * nrm v := fun s => by
    simp only [n]; rw [nrm_add_smul y v s hv, hy]
  have hnpos : ∀ s, 0 < n s := fun s => by
    rw [hn]; nlinarith [nrm_nonneg v, sq_nonneg s]
  have hl : HasDerivAt (fun s : ℝ => y + s • v) v 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const v).const_add y
  have hnd : HasDerivAt n 0 0 := by
    have := nrm_hasDerivAt_comp hl
    simpa [hv] using this
  have hsq := hnd.sqrt (hnpos 0).ne'
  have hinv := hsq.inv (Real.sqrt_pos.2 (hnpos 0)).ne'
  have key := hinv.smul hl
  simp only [zero_div, neg_zero] at key
  have hg0 : (Real.sqrt (n 0))⁻¹ = 1 := by simp [n, hy]
  have e : (fun y => √(n y))⁻¹ 0 • v + (0:ℝ) • (y + (0:ℝ) • v) = v := by
    simp only [Pi.inv_apply, hg0]; simp
  rw [e] at key
  exact key

/-- Directional derivatives via lines. -/
lemma fderiv_line {f : Phase → Phase} {x d v : Phase} (hf : DifferentiableAt ℝ f x)
    (h : HasDerivAt (fun s : ℝ => f (x + s • d)) v 0) : fderiv ℝ f x d = v := by
  have hl : HasDerivAt (fun s : ℝ => x + s • d) d 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const d).const_add x
  have := hf.hasFDerivAt.comp_hasDerivAt_of_eq (0:ℝ) hl (by simp)
  exact this.unique h

def dA : Phase := ![0, 0, 1, 0]

lemma Tm_differentiableAt (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) :
    DifferentiableAt ℝ (Tm γ) (qOf u) := by
  have hq : planeNormSq (pP (qOf u)) ≠ 0 := by rw [pP_qOf, show planeNormSq u = 1 from hu]; norm_num
  exact (Tm_contDiffAt hγ hq).differentiableAt (by simp)

lemma Tm_d_radial (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) :
    fderiv ℝ (Tm γ) (qOf u) (qOf u) = γ u := by
  refine fderiv_line (Tm_differentiableAt hγ hu) ?_
  have h : planeNormSq u = 1 := hu
  have hev : (fun s : ℝ => Tm γ (qOf u + s • qOf u)) =ᶠ[𝓝 0] fun s => (1 + s) • γ u := by
    filter_upwards [Ioi_mem_nhds (show (-1 : ℝ) < 0 by norm_num)] with s hs
    have hs' : 0 < 1 + s := by simp at hs; linarith
    have hq : qOf u + s • qOf u = qOf ((1 + s) • u) := by
      ext i; fin_cases i <;> simp [qOf] <;> ring
    have hpn : planeNormSq ((1 + s) • u) = (1 + s) ^ 2 := by rw [planeNormSq_smul, h, mul_one]
    have hr : rr (qOf ((1 + s) • u)) = 1 + s := by
      simp only [rr, pP_qOf, hpn]; exact Real.sqrt_sq hs'.le
    have huu : uu (qOf ((1 + s) • u)) = u := by
      simp only [uu, hr, pP_qOf, smul_smul, inv_mul_cancel₀ hs'.ne', one_smul]
    rw [hq]
    simp only [Tm, gh, hr, huu]
    have h2 : qOf ((1 + s) • u) 2 = 0 := by simp [qOf]
    have h3 : qOf ((1 + s) • u) 3 = 0 := by simp [qOf]
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero, ν_of_sphere (hγ.sphere u hu)]
  refine HasDerivAt.congr_of_eventuallyEq ?_ hev
  simpa using ((hasDerivAt_id (0:ℝ)).const_add 1).smul_const (γ u)

lemma Km_perp (z : Phase) : phaseDot z (Km z) = 0 := (frame_perp z).2.1
lemma Lm_perp (z : Phase) : phaseDot z (Lm z) = 0 := (frame_perp z).2.2

lemma Tm_d_A (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) :
    fderiv ℝ (Tm γ) (qOf u) dA = Km (γ u) := by
  refine fderiv_line (Tm_differentiableAt hγ hu) ?_
  have h : planeNormSq u = 1 := hu
  have hfun : (fun s : ℝ => Tm γ (qOf u + s • dA)) = fun s => ν (γ u + s • Km (γ u)) := by
    funext s
    have hp : pP (qOf u + s • dA) = u := by
      ext i; fin_cases i <;> simp [pP, qOf, dA]
    have hr : rr (qOf u + s • dA) = 1 := by simp [rr, hp, h]
    have huu : uu (qOf u + s • dA) = u := by simp [uu, hr, hp]
    simp only [Tm, gh, hr, huu, one_smul]
    have h2 : (qOf u + s • dA) 2 = s := by simp [qOf, dA]
    have h3 : (qOf u + s • dA) 3 = 0 := by simp [qOf, dA]
    rw [h2, h3, zero_smul, add_zero]
  rw [hfun]
  exact ν_line ((mem_sphere_iff _).1 (hγ.sphere u hu)) (Km_perp _)

lemma Tm_d_B (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) :
    fderiv ℝ (Tm γ) (qOf u) dB = Lm (γ u) := by
  refine fderiv_line (Tm_differentiableAt hγ hu) ?_
  have h : planeNormSq u = 1 := hu
  have hfun : (fun s : ℝ => Tm γ (qOf u + s • dB)) = fun s => ν (γ u + s • Lm (γ u)) := by
    funext s
    have hp : pP (qOf u + s • dB) = u := by
      ext i; fin_cases i <;> simp [pP, qOf, dB]
    have hr : rr (qOf u + s • dB) = 1 := by simp [rr, hp, h]
    have huu : uu (qOf u + s • dB) = u := by simp [uu, hr, hp]
    simp only [Tm, gh, hr, huu, one_smul]
    have h2 : (qOf u + s • dB) 2 = 0 := by simp [qOf, dB]
    have h3 : (qOf u + s • dB) 3 = s := by simp [qOf, dB]
    rw [h2, h3, zero_smul, add_zero]
  rw [hfun]
  exact ν_line ((mem_sphere_iff _).1 (hγ.sphere u hu)) (Lm_perp _)

/-- The unit tangent curve of the circle. -/
lemma circle_line {u : Plane} (hu : u ∈ unitCircle) :
    HasDerivAt (fun s : ℝ => (Real.sqrt (1 + s ^ 2))⁻¹ • (u + s • circleTangent u))
      (circleTangent u) 0 := by
  have hn : HasDerivAt (fun s : ℝ => 1 + s ^ 2) 0 0 := by
    simpa using ((hasDerivAt_pow 2 (0:ℝ)).const_add 1)
  have hsq := hn.sqrt (by norm_num)
  have hinv := hsq.inv (by norm_num)
  have hl : HasDerivAt (fun s : ℝ => u + s • circleTangent u) (circleTangent u) 0 := by
    simpa using ((hasDerivAt_id (0:ℝ)).smul_const (circleTangent u)).const_add u
  have key := hinv.smul hl
  simp only [zero_div, neg_zero] at key
  have e : (fun y : ℝ => √(1 + y ^ 2))⁻¹ 0 • circleTangent u + (0:ℝ) • (u + (0:ℝ) • circleTangent u)
      = circleTangent u := by simp
  rw [e] at key
  exact key

lemma planeNormSq_line {u : Plane} (hu : u ∈ unitCircle) (s : ℝ) :
    planeNormSq (u + s • circleTangent u) = 1 + s ^ 2 := by
  have h : planeNormSq u = 1 := hu
  simp only [planeNormSq, circleTangent, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h ⊢
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  nlinarith [h]

/-- The tangent vector of the knot. -/
def γd (γ : Plane → Phase) (u : Plane) : Phase := fderiv ℝ γ u (circleTangent u)

lemma Tm_d_T (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) :
    fderiv ℝ (Tm γ) (qOf u) (qOf (circleTangent u)) = γd γ u := by
  refine fderiv_line (Tm_differentiableAt hγ hu) ?_
  set c : ℝ → Plane := fun s => (Real.sqrt (1 + s ^ 2))⁻¹ • (u + s • circleTangent u)
  have hc := circle_line hu
  have hpn : ∀ s, planeNormSq (u + s • circleTangent u) = 1 + s ^ 2 := planeNormSq_line hu
  have hcmem : ∀ s, c s ∈ unitCircle := fun s => by
    show planeNormSq (c s) = 1
    simp only [c]
    rw [planeNormSq_smul, hpn, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hfun : (fun s : ℝ => Tm γ (qOf u + s • qOf (circleTangent u))) =
      fun s => Real.sqrt (1 + s ^ 2) • γ (c s) := by
    funext s
    have hq : qOf u + s • qOf (circleTangent u) = qOf (u + s • circleTangent u) := by
      ext i; fin_cases i <;> simp [qOf]
    have hr : rr (qOf (u + s • circleTangent u)) = Real.sqrt (1 + s ^ 2) := by
      simp [rr, pP_qOf, hpn]
    have huu : uu (qOf (u + s • circleTangent u)) = c s := by
      simp only [uu, hr, pP_qOf, c]
    rw [hq]
    simp only [Tm, gh, hr, huu]
    have h2 : qOf (u + s • circleTangent u) 2 = 0 := by simp [qOf]
    have h3 : qOf (u + s • circleTangent u) 3 = 0 := by simp [qOf]
    rw [h2, h3, zero_smul, zero_smul, add_zero, add_zero, ν_of_sphere (hγ.sphere _ (hcmem s))]
  rw [hfun]
  have hc0 : c 0 = u := by simp [c]
  have hγc : HasDerivAt (fun s => γ (c s)) (γd γ u) 0 := by
    have hγd : HasFDerivAt γ (fderiv ℝ γ u) u :=
      ((hγ.smooth u hu).differentiableAt (by simp)).hasFDerivAt
    exact hγd.comp_hasDerivAt_of_eq (0:ℝ) hc hc0.symm
  have hr : HasDerivAt (fun s : ℝ => Real.sqrt (1 + s ^ 2)) 0 0 := by
    have hn : HasDerivAt (fun s : ℝ => 1 + s ^ 2) 0 0 := by
      simpa using ((hasDerivAt_pow 2 (0:ℝ)).const_add 1)
    simpa using hn.sqrt (by norm_num)
  have key := hr.smul hγc
  have e : Real.sqrt (1 + (0:ℝ) ^ 2) • γd γ u + (0:ℝ) • γ (c 0) = γd γ u := by simp
  rw [e] at key
  exact key

/-- `γ'` is tangent to the sphere. -/
lemma γd_perp (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) : phaseDot (γ u) (γd γ u) = 0 := by
  set c : ℝ → Plane := fun s => (Real.sqrt (1 + s ^ 2))⁻¹ • (u + s • circleTangent u)
  have hc := circle_line hu
  have hpn : ∀ s, planeNormSq (u + s • circleTangent u) = 1 + s ^ 2 := planeNormSq_line hu
  have hcmem : ∀ s, c s ∈ unitCircle := fun s => by
    show planeNormSq (c s) = 1
    simp only [c]
    rw [planeNormSq_smul, hpn, inv_pow, Real.sq_sqrt (by positivity), inv_mul_cancel₀ (by positivity)]
  have hc0 : c 0 = u := by simp [c]
  have hγd : HasFDerivAt γ (fderiv ℝ γ u) u :=
    ((hγ.smooth u hu).differentiableAt (by simp)).hasFDerivAt
  have h1 := nrm_hasDerivAt_comp (hγd.comp_hasDerivAt_of_eq (0:ℝ) hc hc0.symm)
  have hconst : (fun s => nrm ((γ ∘ c) s)) = fun _ => 1 :=
    funext fun s => (mem_sphere_iff _).1 (hγ.sphere _ (hcmem s))
  rw [hconst] at h1
  have := h1.unique (hasDerivAt_const (0:ℝ) (1:ℝ))
  have hc0' : (√(1 + (0:ℝ) ^ 2))⁻¹ • (u + (0:ℝ) • circleTangent u) = u := by simp
  simp only [Function.comp_apply, hc0'] at this
  unfold γd; linarith

end

end SphereFlow

end

section
-- from Scratch/SF19.lean

/-!
# Tubular maps of transverse knots (Blueprint Lemma 2.1, part 3): the tubular neighbourhood

The derivative of `Tm γ` along the core circle is invertible, so `Tm γ` restricts to a
diffeomorphism from an open, `σq`-invariant neighbourhood `U` of the core circle (inside the shell
`|p|² ∈ (3/4, 5/4)`) onto an open neighbourhood of the knot, with a smooth inverse.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable {γ : Plane → Phase}

/-- Inner products of the quaternion frame. -/
lemma frame_dots (z : Phase) :
    phaseDot (Jm z) z = 0 ∧ phaseDot (Jm z) (Km z) = 0 ∧ phaseDot (Jm z) (Lm z) = 0 ∧
    phaseDot (Km z) z = 0 ∧ phaseDot (Km z) (Km z) = nrm z ∧ phaseDot (Km z) (Lm z) = 0 ∧
    phaseDot (Lm z) z = 0 ∧ phaseDot (Lm z) (Lm z) = nrm z ∧ phaseDot (Lm z) (Km z) = 0 := by
  obtain ⟨j0, j1, j2, j3⟩ := Jm_apply z
  obtain ⟨k0, k1, k2, k3⟩ := Km_apply z
  obtain ⟨l0, l1, l2, l3⟩ := Lm_apply z
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    simp only [nrm, phaseDot, j0, j1, j2, j3, k0, k1, k2, k3, l0, l1, l2, l3] <;> ring

/-- Decomposition of a parameter vector. -/
lemma param_decomp {u : Plane} (hu : u ∈ unitCircle) (w : Phase) :
    w = (w 0 * u 0 + w 1 * u 1) • qOf u + (-w 0 * u 1 + w 1 * u 0) • qOf (circleTangent u) +
      w 2 • dA + w 3 • dB := by
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
  ext i; fin_cases i
  · simp [qOf, circleTangent, dA, dB]; linear_combination (-w 0) * h
  · simp [qOf, circleTangent, dA, dB]; linear_combination (-w 1) * h
  · simp [qOf, circleTangent, dA, dB]
  · simp [qOf, circleTangent, dA, dB]

lemma Tm_d_apply (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) (w : Phase) :
    fderiv ℝ (Tm γ) (qOf u) w =
      (w 0 * u 0 + w 1 * u 1) • γ u + (-w 0 * u 1 + w 1 * u 0) • γd γ u +
        w 2 • Km (γ u) + w 3 • Lm (γ u) := by
  conv_lhs => rw [param_decomp hu w]
  simp only [map_add, map_smul, Tm_d_radial hγ hu, Tm_d_T hγ hu, Tm_d_A hγ hu, Tm_d_B hγ hu]

lemma Jm_γd_neg (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) :
    phaseDot (Jm (γ u)) (γd γ u) < 0 := by
  have := hγ.pos u hu
  rw [lam_eq] at this
  unfold γd; linarith

lemma Tm_d_injective (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) :
    Function.Injective (fderiv ℝ (Tm γ) (qOf u)) := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  have hw' := Tm_d_apply hγ hu w
  rw [hw] at hw'
  set z := γ u
  have hz : nrm z = 1 := (mem_sphere_iff _).1 (hγ.sphere u hu)
  obtain ⟨d1, d2, d3, d4, d5, d6, d7, d8, d9⟩ := frame_dots z
  have hzγ := γd_perp hγ hu
  have hJ := Jm_γd_neg hγ hu
  set c1 := w 0 * u 0 + w 1 * u 1
  set c2 := -w 0 * u 1 + w 1 * u 0
  have dot : ∀ v : Phase, phaseDot v (c1 • z + c2 • γd γ u + w 2 • Km z + w 3 • Lm z) =
      c1 * phaseDot v z + c2 * phaseDot v (γd γ u) + w 2 * phaseDot v (Km z) +
        w 3 * phaseDot v (Lm z) := by
    intro v; simp only [phaseDot_add_right, phaseDot_smul_right]
  have e1 := dot z; rw [← hw'] at e1
  have e2 := dot (Jm z); rw [← hw'] at e2
  have e3 := dot (Km z); rw [← hw'] at e3
  have e4 := dot (Lm z); rw [← hw'] at e4
  have h0 : ∀ v : Phase, phaseDot v 0 = 0 := fun v => by simp [phaseDot]
  rw [h0] at e1 e2 e3 e4
  have hzz : phaseDot z z = 1 := hz
  rw [hzz, hzγ, Km_perp, Lm_perp] at e1
  rw [d1, d2, d3] at e2
  rw [d4, d5, d6, hz] at e3
  rw [d7, d8, d9, hz] at e4
  have hc1 : c1 = 0 := by linarith
  have hc2 : c2 = 0 := by
    have : c2 * phaseDot (Jm z) (γd γ u) = 0 := by linarith
    rcases mul_eq_zero.1 this with h | h
    · exact h
    · exact absurd h hJ.ne
  have hw2 : w 2 = 0 := by
    have : c2 * phaseDot (Km z) (γd γ u) + w 2 = 0 := by linarith
    rw [hc2, zero_mul, zero_add] at this; exact this
  have hw3 : w 3 = 0 := by
    have : c2 * phaseDot (Lm z) (γd γ u) + w 3 = 0 := by linarith
    rw [hc2, zero_mul, zero_add] at this; exact this
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
  have hc1' : w 0 * u 0 + w 1 * u 1 = 0 := hc1
  have hc2' : -w 0 * u 1 + w 1 * u 0 = 0 := hc2
  have hw0 : w 0 = 0 := by linear_combination (u 0) * hc1' - (u 1) * hc2' + (-w 0) * h
  have hw1 : w 1 = 0 := by linear_combination (u 1) * hc1' + (u 0) * hc2' + (-w 1) * h
  ext i; fin_cases i <;> simp [hw0, hw1, hw2, hw3]

/-- The derivative along the core is an isomorphism. -/
lemma Tm_d_equiv (hγ : TKnot γ) {u : Plane} (hu : u ∈ unitCircle) :
    ∃ e : Phase ≃L[ℝ] Phase, fderiv ℝ (Tm γ) (qOf u) = (e : Phase →L[ℝ] Phase) :=
  ⟨(LinearEquiv.ofInjectiveEndo _ (Tm_d_injective hγ hu)).toContinuousLinearEquiv, by
    ext v; rfl⟩

/-! ### Compactness of the core -/

lemma unitCircle_isCompact : IsCompact unitCircle := by
  have hc : IsClosed unitCircle :=
    isClosed_eq planeNormSq_contDiff.continuous continuous_const
  refine Metric.isCompact_of_isClosed_isBounded hc ?_
  refine (Metric.isBounded_iff_subset_closedBall 0).2 ⟨1, fun u hu => ?_⟩
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
  rw [Metric.mem_closedBall, dist_zero_right]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs, abs_le]
  fin_cases i <;> simp <;> constructor <;> nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

lemma qOf_continuous : Continuous qOf := by
  unfold qOf; refine continuous_pi fun i => ?_; fin_cases i <;> simp <;> fun_prop

lemma core_isCompact : IsCompact (qOf '' unitCircle) :=
  unitCircle_isCompact.image qOf_continuous

/-! ### The tubular neighbourhood -/

theorem knot_tube (hγ : TKnot γ) :
    ∃ U : Set Phase, ∃ g : Phase → Phase, IsOpen U ∧ qOf '' unitCircle ⊆ U ∧
      (∀ q ∈ U, planeNormSq (pP q) ∈ Ioo (3/4 : ℝ) (5/4)) ∧ (∀ q ∈ U, σq q ∈ U) ∧
      InjOn (Tm γ) U ∧ IsOpen (Tm γ '' U) ∧ (∀ q ∈ U, g (Tm γ q) = q) ∧
      (∀ y ∈ Tm γ '' U, ContDiffAt ℝ ∞ g y) := by
  have hTc := Tc_contDiff hγ
  have hcore1 : ∀ c ∈ qOf '' unitCircle, planeNormSq (pP c) ∈ Ioo (3/4 : ℝ) (5/4) := by
    rintro _ ⟨u, hu, rfl⟩
    rw [pP_qOf, show planeNormSq u = 1 from hu]; norm_num
  obtain ⟨U₀, hU₀, hCU₀, hU₀i, hU₀img, g, hg, hgs⟩ :=
    Embed.embedding_near_compact hTc core_isCompact
      (fun c hc c' hc' h => by
        obtain ⟨u, hu, rfl⟩ := hc; obtain ⟨v, hv, rfl⟩ := hc'
        rw [(Tc_eventuallyEq (hcore1 _ ⟨u, hu, rfl⟩)).eq_of_nhds,
          (Tc_eventuallyEq (hcore1 _ ⟨v, hv, rfl⟩)).eq_of_nhds, Tm_qOf hγ hu, Tm_qOf hγ hv] at h
        rw [hγ.inj hu hv h])
      (fun c hc => by
        obtain ⟨u, hu, rfl⟩ := hc
        rw [(Tc_eventuallyEq (hcore1 _ ⟨u, hu, rfl⟩)).fderiv_eq]
        exact Tm_d_equiv hγ hu)
  have hn : Continuous fun q : Phase => planeNormSq (pP q) :=
    (planeNormSq_contDiff.comp pP_contDiff).continuous
  set Sh := (fun q : Phase => planeNormSq (pP q)) ⁻¹' Ioo (3/4 : ℝ) (5/4)
  have hSh : IsOpen Sh := isOpen_Ioo.preimage hn
  set U := (U₀ ∩ Sh) ∩ σq ⁻¹' (U₀ ∩ Sh)
  have hUo : IsOpen U := (hU₀.inter hSh).inter ((hU₀.inter hSh).preimage σq_continuous)
  have hUsub : U ⊆ U₀ := fun q hq => hq.1.1
  have hTcTm : ∀ q ∈ U, Tc γ q = Tm γ q := fun q hq => by
    simp only [Tc, χc_one ⟨(hq.1.2).1.le, (hq.1.2).2.le⟩, one_smul]
  have hσmem : ∀ u ∈ unitCircle, σq (qOf u) ∈ U₀ ∩ Sh := by
    intro u hu
    rw [σq_qOf]
    have hu' : -u ∈ unitCircle := by
      show planeNormSq (-u) = 1; rw [planeNormSq_neg]; exact hu
    exact ⟨hCU₀ ⟨-u, hu', rfl⟩, hcore1 _ ⟨-u, hu', rfl⟩⟩
  refine ⟨U, g, hUo, ?_, fun q hq => hq.1.2, ?_, ?_, ?_, ?_, ?_⟩
  · rintro _ ⟨u, hu, rfl⟩
    exact ⟨⟨hCU₀ ⟨u, hu, rfl⟩, hcore1 _ ⟨u, hu, rfl⟩⟩, hσmem u hu⟩
  · intro q hq
    refine ⟨hq.2, ?_⟩
    show σq (σq q) ∈ U₀ ∩ Sh
    rw [σq_σq]; exact hq.1
  · intro a ha b hb hab
    rw [← hTcTm a ha, ← hTcTm b hb] at hab
    exact hU₀i (hUsub ha) (hUsub hb) hab
  · have : Tm γ '' U = Tc γ '' U := image_congr fun q hq => (hTcTm q hq).symm
    rw [this]
    exact (Embed.injOn_nhds_of_compact hTc.continuous core_isCompact (by
      intro a ha b hb h; exact hU₀i (hCU₀ ha) (hCU₀ hb) h) (fun c hc =>
        ⟨U₀, hU₀.mem_nhds (hCU₀ hc), hU₀i⟩) |> fun _ =>
      by
        rw [isOpen_iff_mem_nhds]
        rintro _ ⟨q, hq, rfl⟩
        have h1 : Tc γ '' U₀ ∈ 𝓝 (Tc γ q) := hU₀img.mem_nhds ⟨q, hUsub hq, rfl⟩
        -- the image of the open subset `U` of `U₀` is open, via the smooth inverse
        have hgc : ContinuousAt g (Tc γ q) := (hgs _ ⟨q, hUsub hq, rfl⟩).continuousAt
        have hgq : g (Tc γ q) = q := hg q (hUsub hq)
        have h2 : g ⁻¹' U ∈ 𝓝 (Tc γ q) := hgc.preimage_mem_nhds (by rw [hgq]; exact hUo.mem_nhds hq)
        filter_upwards [h1, h2] with y hy1 hy2
        obtain ⟨x, hx, rfl⟩ := hy1
        rw [mem_preimage, hg x hx] at hy2
        exact ⟨x, hy2, rfl⟩)
  · intro q hq
    rw [← hTcTm q hq]; exact hg q (hUsub hq)
  · rintro _ ⟨q, hq, rfl⟩
    rw [← hTcTm q hq]; exact hgs _ ⟨q, hUsub hq, rfl⟩

end

end SphereFlow

end

section
-- from Scratch/SF20.lean

/-!
# Blueprint Lemma 2.1, part 4: the comparison map `Ψ₀ = Tm γ₂ ∘ (Tm γ₁)⁻¹`

On the tubular neighbourhood `W₁` of `K₁ = γ₁(S¹)`:
* `Ψ₀` is smooth, odd, preserves `|y|`, and maps `γ₁ u ↦ γ₂ u`;
* `DΨ₀` sends `(γ₁, γ₁', Kγ₁, Lγ₁)` to `(γ₂, γ₂', Kγ₂, Lγ₂)` along the knot;
* `Ψ₀^*λ = h(u) · λ` at `γ₁ u` as full ambient covectors (`h > 0`);
* `κ(Ψ₀^*λ) > 0` at `γ₁ u`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

/-- A tube around a knot. -/
structure Tube (γ : Plane → Phase) where
  U : Set Phase
  g : Phase → Phase
  isOpen : IsOpen U
  core : qOf '' unitCircle ⊆ U
  shell : ∀ q ∈ U, planeNormSq (pP q) ∈ Ioo (3/4 : ℝ) (5/4)
  symm : ∀ q ∈ U, σq q ∈ U
  inj : InjOn (Tm γ) U
  openImg : IsOpen (Tm γ '' U)
  left : ∀ q ∈ U, g (Tm γ q) = q
  smooth : ∀ y ∈ Tm γ '' U, ContDiffAt ℝ ∞ g y

lemma Tube.exists {γ : Plane → Phase} (hγ : TKnot γ) : Nonempty (Tube γ) := by
  obtain ⟨U, g, h1, h2, h3, h4, h5, h6, h7, h8⟩ := knot_tube hγ
  exact ⟨⟨U, g, h1, h2, h3, h4, h5, h6, h7, h8⟩⟩

variable {γ₁ γ₂ : Plane → Phase} (hγ₁ : TKnot γ₁) (hγ₂ : TKnot γ₂) (T : Tube γ₁)

lemma Tube.shell_ne {q : Phase} (hq : q ∈ T.U) : planeNormSq (pP q) ≠ 0 := by
  have := (T.shell q hq).1; intro h; rw [h] at this; norm_num at this

/-! ### `λ` along the frame -/

end

end SphereFlow

end

section
-- from Scratch/SF22.lean

/-!
# `κ` for scaled forms and convex combinations; cut-off products

* `kappa_comb`: `κ` is affine in the derivative `B` when the value `A` is fixed.
* `kappa_scaled`: for `β = H • λ`, `κ = H² · Tz(z, Jz, Kz, Lz)` (`= H²/2` on `S³`).
* `cutoff_smul_contDiff`: `ρ • F` is smooth if `F` is smooth on an open set containing `tsupport ρ`.
* `GrayIn.X_eq_zero_of_Ad`: the Gray vector vanishes when `Ad = 0`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

open SmoothFlow

variable {β : Phase → (Phase →L[ℝ] ℝ)}

lemma infty_add_one : (∞ : WithTop ℕ∞) + 1 ≤ ∞ := by
  rw [← ENat.coe_top_add_one]; exact le_rfl

end

end SphereFlow

end

section
-- from Scratch/EA1.lean

/-!
# Elliptic point normal form, part 1: unitary maps of `S³`

For `p ∈ ℝ⁴` the real form of the `SU(2)` matrix `[[w̄₂, w₁], [-w̄₁, w₂]]` (`w₁ = p₀ + i p₂`,
`w₂ = p₁ + i p₃`) is a linear map `Lu p` with `Lu p (0,1,0,0) = p`, `|Lu p y|² = |p|²|y|²` and
`λ_{Lu p y}(Lu p v) = |p|² λ_y(v)`. For `p ∈ S³` it is an equivariant strict contactomorphism.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

/-- The unitary map sending `p₀ = (0,1,0,0)` to `p`. -/
def LuFun (p y : Phase) : Phase :=
  ![p 1 * y 0 + p 3 * y 2 + p 0 * y 1 - p 2 * y 3,
    -p 0 * y 0 - p 2 * y 2 + p 1 * y 1 - p 3 * y 3,
    p 1 * y 2 - p 3 * y 0 + p 0 * y 3 + p 2 * y 1,
    -p 0 * y 2 + p 2 * y 0 + p 1 * y 3 + p 3 * y 1]

/-- Its adjoint. -/
def LuAdj (p y : Phase) : Phase :=
  ![p 1 * y 0 - p 0 * y 1 - p 3 * y 2 + p 2 * y 3,
    p 0 * y 0 + p 1 * y 1 + p 2 * y 2 + p 3 * y 3,
    p 3 * y 0 - p 2 * y 1 + p 1 * y 2 - p 0 * y 3,
    -p 2 * y 0 - p 3 * y 1 + p 0 * y 2 + p 1 * y 3]

/-- As a continuous linear map. -/
def Lu (p : Phase) : Phase →L[ℝ] Phase :=
  LinearMap.toContinuousLinearMap
    { toFun := LuFun p
      map_add' := fun a b => by ext i; fin_cases i <;> simp [LuFun] <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [LuFun] <;> ring }

def LuA (p : Phase) : Phase →L[ℝ] Phase :=
  LinearMap.toContinuousLinearMap
    { toFun := LuAdj p
      map_add' := fun a b => by ext i; fin_cases i <;> simp [LuAdj] <;> ring
      map_smul' := fun c a => by ext i; fin_cases i <;> simp [LuAdj] <;> ring }

end

end SphereFlow

end

section
-- from Scratch/EA2.lean

/-!
# Elliptic point normal form, part 2: reparametrizing the characteristic field

For a reparametrization `f ∘ ψ` of a disk map,

  `diskCharacteristic (f ∘ ψ) v = adj (Dψ v) (diskCharacteristic f (ψ v))`,

where `adj` is the `2 × 2` adjugate. Consequently, at a zero `v₀` with `ψ v₀ = u₀` and
`D(char f)(u₀) = κ • id`, the linearization of `char (f ∘ ψ)` at `v₀` is `κ det(Dψ v₀) • id`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1

/-- Matrix entries of a planar linear map: `mat M i j = (M e_j) i`. -/
def mat (M : Plane →L[ℝ] Plane) (i j : Fin 2) : ℝ := M (planeCoordinateVector j) i

def detP (M : Plane →L[ℝ] Plane) : ℝ := mat M 0 0 * mat M 1 1 - mat M 0 1 * mat M 1 0

variable {f : Plane → Phase} {ψ : Plane → Plane}

end

end SphereFlow

end

section
-- from Scratch/EA4.lean

/-!
# Elliptic point normal form, part 4: the rotated disk and its projection

For a disk `D` with `D 0 = p ∈ S³`, an elliptic zero of its characteristic field at `0` and
`D` mapping a neighbourhood of `0` into `S³`, the rotated disk `D̃ = Lu(p)⁻¹ ∘ D` passes through
`p₀ = (0,1,0,0)`, has the same characteristic field, and `π ∘ D̃` (`π y = (y₀, y₂)`) has invertible
derivative at `0`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1

/-- The projection `π y = (y₀, y₂)`. -/
def πL : Phase →L[ℝ] Plane :=
  LinearMap.toContinuousLinearMap
    { toFun := fun y => ![y 0, y 2]
      map_add' := fun a b => by ext i; fin_cases i <;> simp
      map_smul' := fun c a => by ext i; fin_cases i <;> simp }

/-- Elliptic-centre data for a disk map near `0`. -/
structure ECentre (D : Plane → Phase) (r : ℝ) : Prop where
  rpos : 0 < r
  smooth : ∀ u ∈ Metric.ball (0 : Plane) r, ContDiffAt ℝ ∞ D u
  sphere : ∀ u ∈ Metric.ball (0 : Plane) r, D u ∈ unitThreeSphere
  imm : Function.Injective (fderiv ℝ D 0)
  zero : diskCharacteristic D 0 = 0

variable {D : Plane → Phase} {r : ℝ}

/-- The rotated disk. -/
def Dt (D : Plane → Phase) (u : Plane) : Phase := LuA (D 0) (D u)

end

end SphereFlow

end

section
-- from Scratch/EA5.lean

/-!
# Elliptic point normal form, part 5: the graph chart

`F = π ∘ D̃` is a diffeomorphism near `0` with smooth local inverse `σ`; the surface
`g = D̃ ∘ σ` is a graph `g a = (a₀, Y₁ a, a₁, G a)` near `0` with `G 0 = 0`, `DG 0 = 0`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

local notation "sT" => Real.smoothTransition

variable {D : Plane → Phase} {r : ℝ}

/-- The projected rotated disk. -/
def Fp (D : Plane → Phase) (u : Plane) : Plane := πL (Dt D u)

/-- Graph chart data. -/
structure GChart (D : Plane → Phase) (r : ℝ) where
  U : Set Plane
  σ : Plane → Plane
  isOpen : IsOpen U
  zero : (0 : Plane) ∈ U
  sub : U ⊆ Metric.ball 0 (1 : ℝ)
  subr : U ⊆ Metric.ball 0 r
  inj : InjOn (Fp D) U
  openImg : IsOpen (Fp D '' U)
  left : ∀ u ∈ U, σ (Fp D u) = u
  smooth : ∀ a ∈ Fp D '' U, ContDiffAt ℝ ∞ σ a

end

end SphereFlow

end

section
-- from Scratch/EA8.lean

/-!
# Elliptic point normal form, part 8: the 2-jet of the graph at the centre

If `D(char D)(0) = κ • id`, then the graph function satisfies `G 0 = 0`, `DG 0 = 0` and
`D²G 0 = 0`; moreover `κ · det Dσ(0) = -1/2`.
-/

open BirkhoffGlobalSection Set Filter Topology
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

local notation "e0" => planeCoordinateVector 0
local notation "e1" => planeCoordinateVector 1

variable {D : Plane → Phase} {r : ℝ} (h : ECentre D r) (C : GChart D r)

lemma diskChar_contDiffAt {f : Plane → Phase} {u : Plane} (hf : ContDiffAt ℝ ∞ f u) :
    ContDiffAt ℝ ∞ (diskCharacteristic f) u := by
  have hD : ContDiffAt ℝ ∞ (fderiv ℝ f) u := hf.fderiv_right infty_add_one
  have hl := lamL.contDiff.contDiffAt.comp u hf
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact hl.clm_apply (hD.clm_apply contDiffAt_const)
  · exact (hl.clm_apply (hD.clm_apply contDiffAt_const)).neg

end

end SphereFlow

end

section
-- from Scratch/DD1.lean

/-!
# Disk dynamics, part 1: the characteristic field of a rational disk as a planar source disk

Given a `PositiveEllipticRationalDisk` whose characteristic field has no periodic orbit in the
punctured open disk, we build a bounded Lipschitz planar field that agrees with the characteristic
field (in complex coordinates) on the closed unit disk and satisfies the source-disk hypotheses.
-/

open BirkhoffGlobalSection Set Filter Topology Planar
open scoped ContDiff NNReal

namespace DiskDyn

noncomputable section

/-- Complex coordinates on the parameter plane. -/
def eC : ℂ ≃L[ℝ] Plane :=
  Complex.equivRealProdCLM.trans (ContinuousLinearEquiv.finTwoArrow ℝ ℝ).symm

lemma eC_apply0 (w : ℂ) : eC w 0 = w.re := rfl
lemma eC_apply1 (w : ℂ) : eC w 1 = w.im := rfl

lemma eC_symm_re (u : Plane) : (eC.symm u).re = u 0 := rfl
lemma eC_symm_im (u : Plane) : (eC.symm u).im = u 1 := rfl

lemma planeNormSq_eC (w : ℂ) : planeNormSq (eC w) = ‖w‖ ^ 2 := by
  rw [planeNormSq, eC_apply0, eC_apply1, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

lemma mem_closedUnitDisk_eC {w : ℂ} : eC w ∈ closedUnitDisk ↔ ‖w‖ ≤ 1 := by
  simp only [closedUnitDisk, mem_setOf_eq, planeNormSq_eC]
  constructor
  · intro h; nlinarith [norm_nonneg w]
  · intro h; nlinarith [norm_nonneg w]

lemma mem_openUnitDisk_eC {w : ℂ} : eC w ∈ openUnitDisk ↔ ‖w‖ < 1 := by
  simp only [openUnitDisk, mem_setOf_eq, planeNormSq_eC]
  constructor
  · intro h; nlinarith [norm_nonneg w]
  · intro h; nlinarith [norm_nonneg w]

lemma mem_unitCircle_eC {w : ℂ} : eC w ∈ unitCircle ↔ ‖w‖ = 1 := by
  simp only [unitCircle, mem_setOf_eq, planeNormSq_eC]
  constructor
  · intro h; nlinarith [norm_nonneg w, sq_nonneg (‖w‖ - 1), sq_nonneg (‖w‖ + 1)]
  · intro h; rw [h]; norm_num

/-- The characteristic field in complex coordinates. -/
def Yc (f : Plane → Phase) (w : ℂ) : ℂ := eC.symm (diskCharacteristic f (eC w))

lemma Yc_contDiffAt {f : Plane → Phase} {w : ℂ} (h : ContDiffAt ℝ ∞ f (eC w)) :
    ContDiffAt ℝ ∞ (Yc f) w :=
  eC.symm.contDiff.contDiffAt.comp w
    ((SphereFlow.diskChar_contDiffAt h).comp w eC.contDiff.contDiffAt)

variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)

lemma Yc_ne {w : ℂ} (hw0 : w ≠ 0) (hw : ‖w‖ < 1) : Yc D.disk w ≠ 0 := by
  intro h
  have h1 : diskCharacteristic D.disk (eC w) = 0 := by
    have := congrArg eC h; simpa [Yc] using this
  have := (D.characteristic_zero (eC w) (mem_openUnitDisk_eC.2 hw)).1 h1
  exact hw0 (by simpa using congrArg eC.symm this)

lemma circleTangent_eq (u : Plane) :
    circleTangent u = (-u 1) • planeCoordinateVector 0 + (u 0) • planeCoordinateVector 1 := by
  funext i; fin_cases i <;> simp [circleTangent, planeCoordinateVector]

end

end DiskDyn

end

section
-- from Scratch/LS1.lean

/-!
# Leaf structure, part 1: a smooth characteristic flow inside the open disk

We cut the characteristic field off inside the open unit disk (where the disk map is genuinely
`C^∞`), obtaining a smooth compactly supported planar field whose flow is jointly `C^∞`, and which
is a source disk of radius `ρ₁ < 1`.
-/

open BirkhoffGlobalSection Set Filter Topology Planar
open scoped ContDiff NNReal

namespace Planar.LField

/-- A smooth compactly supported field as an `LField`. -/
noncomputable def ofSmooth (Y : ℂ → ℂ) (hY : ContDiff ℝ ∞ Y) (hs : HasCompactSupport Y) : LField where
  X := Y
  L := (ContDiff.lipschitzWith_of_hasCompactSupport hs hY (by simp)).choose
  lip := (ContDiff.lipschitzWith_of_hasCompactSupport hs hY (by simp)).choose_spec
  M := (hs.exists_bound_of_continuous hY.continuous).choose
  bdd := (hs.exists_bound_of_continuous hY.continuous).choose_spec

end Planar.LField

namespace DiskDyn

noncomputable section

variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)

/-- The smooth characteristic flow data. -/
structure SmoothDiskFlow where
  ρ₁ : ℝ
  ρ₂ : ℝ
  hρ₁ : 0 < ρ₁
  hρ₁₂ : ρ₁ < ρ₂
  hρ₂ : ρ₂ < 1
  Y : ℂ → ℂ
  smooth : ContDiff ℝ ∞ Y
  supp : HasCompactSupport Y
  agree : ∀ w : ℂ, ‖w‖ ≤ ρ₂ → Y w = Yc D.disk w
  S : (LField.ofSmooth Y smooth supp).SourceDisk
  SR : S.R = ρ₁

end

end DiskDyn

end

section
-- from Scratch/LS2.lean

/-!
# Leaf structure, part 2: exit times and the exit map are smooth

For a source disk of radius `R` with a jointly smooth flow, every orbit crosses the circle of
radius `R` at most once; for points of the punctured closed disk it does cross, and the crossing
time is a smooth function of the starting point (implicit function theorem).
-/

open Set Filter Topology Planar
open scoped ContDiff NNReal

namespace Planar

noncomputable section

namespace LField

variable {V : LField} (S : V.SourceDisk)

open Classical in
/-- The crossing time (`0` if there is none). -/
def SourceDisk.exitTime (w : ℂ) : ℝ := if h : ∃ t, ‖V.Fl t w‖ = S.R then h.choose else 0

/-- The exit map. -/
def SourceDisk.exitPt (w : ℂ) : ℂ := V.Fl (S.exitTime w) w

end LField

end

end Planar

end

section
-- from Scratch/EA13.lean

/-!
# Elliptic point normal form, part 13: preparations for the modified disk
-/

open BirkhoffGlobalSection Set Filter Topology Metric
open scoped ContDiff NNReal

namespace SphereFlow

noncomputable section

variable {D : Plane → Phase} {r : ℝ} (h : ECentre D r) (C : GChart D r)

/-- The standard model disk near `p₀`. -/
def model (a : Plane) : Phase := ![a 0, Real.sqrt (1 - planeNormSq a), a 1, 0]

end

end SphereFlow

end

section
-- from Scratch/LS4.lean

/-!
# Leaf structure, part 4: orbits in the centre chart are rays

Packaging the standardized chart, and showing that along an orbit segment inside the chart the
chart image moves outward along a fixed ray.
-/

open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal

namespace DiskDyn

noncomputable section

variable {K : Set Phase}

/-- A standardizing centre chart. -/
structure CenterChart (D : PositiveEllipticRationalDisk K) where
  W : Set Plane
  Wopen : IsOpen W
  zero_mem : (0 : Plane) ∈ W
  φ : Plane → Plane
  φ0 : φ 0 = 0
  smooth : ∀ u ∈ W, ContDiffAt ℝ ∞ φ u
  inj : InjOn φ W
  eq : ∀ u ∈ W, D.disk u = Lu (D.disk 0) (model (φ u))
  lt1 : ∀ u ∈ W, planeNormSq (φ u) < 1
  det0 : detP (fderiv ℝ φ 0) < 0

namespace CenterChart

variable {D : PositiveEllipticRationalDisk K} (cc : CenterChart D)

/-- The part of the chart where the orientation is reversed. -/
def Wn : Set Plane := {u | u ∈ cc.W ∧ detP (fderiv ℝ cc.φ u) < 0}

/-- The chart in complex coordinates. -/
def ψ (w : ℂ) : ℂ := eC.symm (cc.φ (eC w))

end CenterChart

end

end DiskDyn

end

section
-- from Scratch/LS5.lean

/-!
# Leaf structure, part 5: the two transversal circles

For the smooth characteristic flow we use two transversal circles: the outer circle of radius
`ρ₁` and a small inner circle of radius `r₁`. Every orbit of the punctured disk of radius `ρ₁`
crosses each of them exactly once, and the crossing maps between them are smooth and inverse
to each other.
-/

open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal

namespace Planar.LField

variable {V : LField}

/-- Shrinking the source radius. -/
def SourceDisk.shrink (S : V.SourceDisk) (r : ℝ) (hr : 0 < r) (hrS : r ≤ S.r₀)
    (hnz : ∀ y, r ≤ ‖y‖ → ‖y‖ ≤ S.R → V.X y ≠ 0) : V.SourceDisk where
  R := S.R
  r₀ := r
  c := S.c
  hr₀ := hr
  hr₀1 := lt_of_le_of_lt hrS S.hr₀1
  hc := S.hc
  src y hy := S.src y (hy.trans hrS)
  out := S.out
  nz := hnz
  noper := S.noper

end Planar.LField

end

section
-- from Scratch/LS6.lean

/-!
# Leaf structure, part 6: a smooth local inverse of the centre chart
-/

open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal

namespace DiskDyn

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}

namespace CenterChart

variable (cc : CenterChart D)

/-- A smooth local inverse of the chart. -/
structure LocalInv where
  s : ℝ
  hs : 0 < s
  g : ℂ → ℂ
  g0 : g 0 = 0
  smooth : ∀ a : ℂ, ‖a‖ < s → ContDiffAt ℝ ∞ g a
  inW : ∀ a : ℂ, ‖a‖ < s → eC (g a) ∈ cc.Wn
  right : ∀ a : ℂ, ‖a‖ < s → cc.ψ (g a) = a
  left : ∃ r > 0, ∀ w : ℂ, ‖w‖ < r → ‖cc.ψ w‖ < s → g (cc.ψ w) = w

end CenterChart

end

end DiskDyn

end

section
-- from Scratch/LS8.lean

/-!
# Leaf structure, part 8: the leaf data of a standardized disk
-/

open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow
open scoped ContDiff NNReal

namespace DiskDyn

noncomputable section

variable {K : Set Phase}

/-- All the choices describing the leaves of a standardized disk. -/
structure LeafData (D : PositiveEllipticRationalDisk K) where
  cc : CenterChart D
  sdf : SmoothDiskFlow D
  li : cc.LocalInv
  r₁ : ℝ
  hr₁ : 0 < r₁
  hr₁S : r₁ ≤ sdf.S.r₀
  hr₁W : ∀ w : ℂ, ‖w‖ ≤ r₁ → eC w ∈ cc.Wn
  rl : ℝ
  hrl : 0 < rl
  hrl₁ : rl ≤ r₁ / 2
  hleft : ∀ w : ℂ, ‖w‖ < rl → ‖cc.ψ w‖ < li.s → li.g (cc.ψ w) = w
  m : ℝ
  hm : 0 < m
  hlow : ∀ w : ℂ, rl ≤ ‖w‖ → ‖w‖ ≤ r₁ → m ≤ ‖cc.ψ w‖
  s₀ : ℝ
  hs₀ : 0 < s₀
  hs₀m : s₀ < m
  hs₀s : s₀ < li.s
  hs₀g : ∀ a : ℂ, ‖a‖ ≤ s₀ → ‖li.g a‖ < rl

namespace LeafData

variable {D : PositiveEllipticRationalDisk K} (L : LeafData D)

/-- The flow. -/
abbrev V : LField := LField.ofSmooth L.sdf.Y L.sdf.smooth L.sdf.supp

lemma Y_ne {y : ℂ} (hy0 : 0 < ‖y‖) (hy : ‖y‖ ≤ L.sdf.ρ₁) : L.sdf.Y y ≠ 0 := by
  rw [L.sdf.agree y (by linarith [L.sdf.hρ₁₂])]
  exact Yc_ne D (fun h => by rw [h, norm_zero] at hy0; linarith)
    (by linarith [L.sdf.hρ₁₂, L.sdf.hρ₂])

/-- The outer source disk (small source radius). -/
def SB : L.V.SourceDisk :=
  L.sdf.S.shrink (L.r₁ / 2) (by linarith [L.hr₁]) (by linarith [L.hr₁S, L.hr₁])
    (fun y hy1 hy2 => L.Y_ne (by linarith [L.hr₁]) (by rw [← L.sdf.SR]; exact hy2))

/-- Leaf start points. -/
def st (θ : ℝ) : ℂ := L.li.g ((L.s₀ : ℂ) * Complex.exp (θ * Complex.I))

end LeafData

end

end DiskDyn

end

section
-- from Scratch/LS10.lean

/-!
# Leaf structure, part 10: the exit map from centre angles to the outer circle
-/

open BirkhoffGlobalSection Set Filter Topology Planar SphereFlow Real
open scoped ContDiff NNReal

namespace DiskDyn

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}

namespace LeafData

variable (L : LeafData D)

/-- The exit map: the leaf leaving the centre at angle `θ` exits the outer circle at `E θ`. -/
def E (θ : ℝ) : ℂ := L.SB.exitPt (L.st θ)

end LeafData

end

end DiskDyn

end

section
-- from Scratch/RD1.lean

/-!
# Collar rounding, part 1: the disk in tube coordinates near its boundary
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)

lemma unitCircle_sub {u : Plane} (hu : u ∈ unitCircle) : u ∈ closedUnitDisk := by
  simp only [unitCircle, closedUnitDisk, mem_setOf_eq] at hu ⊢; linarith

lemma neg_unitCircle {u : Plane} (hu : u ∈ unitCircle) : -u ∈ unitCircle := by
  simp only [unitCircle, mem_setOf_eq, planeNormSq, Pi.neg_apply, neg_sq] at hu ⊢; exact hu

/-- The boundary of a positive elliptic rational disk is an equivariant transverse knot. -/
theorem tknot : TKnot D.disk where
  smooth u hu := D.smooth u (unitCircle_sub hu)
  sphere u hu := D.sphere u (unitCircle_sub hu)
  inj := D.injective.mono fun u hu => unitCircle_sub hu
  odd u hu := by
    have := (D.antipodal_fibers u (unitCircle_sub hu) (-u) (unitCircle_sub (neg_unitCircle hu))).2
      ⟨hu, neg_unitCircle hu, rfl⟩
    rw [this, neg_neg]
  pos u hu := D.positive_boundary u hu

/-- A tube around the boundary knot. -/
def tube : Tube D.disk := (Tube.exists (tknot D)).some

/-- Tube coordinates of the disk. -/
def Q (u : Plane) : Phase := (tube D).g (D.disk u)

lemma Q_circle {u : Plane} (hu : u ∈ unitCircle) : Q D u = qOf u := by
  have hq : qOf u ∈ (tube D).U := (tube D).core ⟨u, hu, rfl⟩
  rw [Q, ← Tm_qOf (tknot D) hu, (tube D).left _ hq]

/-- The normal part of the tube coordinates. -/
def N (u : Plane) : Plane := ![Q D u 2, Q D u 3]

lemma N_circle {u : Plane} (hu : u ∈ unitCircle) : N D u = 0 := by
  rw [N, Q_circle D hu]; ext i; fin_cases i <;> simp [qOf]

end

end Rounding

end

section
-- from Scratch/RD2.lean

/-!
# Collar rounding, part 2: the inward boundary direction is transverse to the knot
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)

/-- The normal part of the tube-coordinate derivative of the inward radial direction. -/
def wdir (e : Plane) : Plane :=
  ![-(fderiv ℝ (tube D).g (D.disk e) (fderiv ℝ D.disk e e)) 2,
    -(fderiv ℝ (tube D).g (D.disk e) (fderiv ℝ D.disk e e)) 3]

end

end Rounding

end

section
-- from Scratch/RD4.lean

/-!
# Collar rounding, part 4: the collar chart is injective near the boundary circle
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)

/-- The planar (slice) part of the tube coordinates. -/
def P (u : Plane) : Plane := pP (Q D u)

/-- Normalization of a plane vector. -/
def nz (v : Plane) : Plane := (Real.sqrt (planeNormSq v))⁻¹ • v

/-- The normalized slice map. -/
def Pn (u : Plane) : Plane := nz (P D u)

/-- The collar chart. -/
def Φ (u : Plane) : Plane := planeNormSq u • Pn D u

lemma fderiv_planeNormSq_apply (a v : Plane) :
    fderiv ℝ planeNormSq a v = 2 * (a 0 * v 0 + a 1 * v 1) := by
  have hp0 : HasFDerivAt (fun a : Plane => a 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 0).hasFDerivAt
  have hp1 : HasFDerivAt (fun a : Plane => a 1)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1) a :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 => ℝ) 1).hasFDerivAt
  have h : HasFDerivAt (fun a : Plane => a 0 ^ 2 + a 1 ^ 2) _ a := (hp0.pow 2).add (hp1.pow 2)
  rw [show planeNormSq = fun a : Plane => a 0 ^ 2 + a 1 ^ 2 from rfl, h.fderiv]
  simp; ring

lemma P_circle {e : Plane} (he : e ∈ unitCircle) : P D e = e := by
  rw [P, Q_circle D he, pP_qOf]

lemma Pn_circle {e : Plane} (he : e ∈ unitCircle) : Pn D e = e := by
  rw [Pn, nz, P_circle D he, show planeNormSq e = 1 from he, Real.sqrt_one, inv_one, one_smul]

lemma Φ_circle {e : Plane} (he : e ∈ unitCircle) : Φ D e = e := by
  rw [Φ, Pn_circle D he, show planeNormSq e = 1 from he, one_smul]

lemma pP_linear : ∃ L : Phase →L[ℝ] Plane, ∀ q, pP q = L q :=
  ⟨⟨⟨⟨fun q => ![q 0, q 1], fun a b => by ext i; fin_cases i <;> simp⟩,
    fun c a => by ext i; fin_cases i <;> simp⟩, by fun_prop⟩, fun q => rfl⟩

end

end Rounding

end

section
-- from Scratch/RD6.lean

/-!
# Collar rounding, part 6: the inverse collar chart
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)

/-- Points where the collar chart is a local diffeomorphism of class `C¹`. -/
def Good : Set Plane :=
  {u | ContDiffAt ℝ 1 (Φ D) u ∧ Function.Injective (fderiv ℝ (Φ D) u)}

end

end Rounding

end

section
-- from Scratch/RD7.lean

/-!
# Collar rounding, part 7: the inverse collar chart and a uniform annulus
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)

/-- A chosen collar region. -/
structure Collar where
  U : Set Plane
  isOpen : IsOpen U
  circle : unitCircle ⊆ U
  good : U ⊆ Good D
  inj : InjOn (Φ D) U
  openImg : IsOpen (Φ D '' U)

variable {D} (C : Collar D)

open Classical in
/-- The inverse collar chart. -/
def Collar.inv (z : Plane) : Plane := if h : ∃ u ∈ C.U, Φ D u = z then h.choose else 0

lemma Collar.inv_spec {z : Plane} (hz : z ∈ Φ D '' C.U) : C.inv z ∈ C.U ∧ Φ D (C.inv z) = z := by
  have h : ∃ u ∈ C.U, Φ D u = z := hz
  rw [Collar.inv, dif_pos h]; exact h.choose_spec

lemma Collar.inv_Φ {u : Plane} (hu : u ∈ C.U) : C.inv (Φ D u) = u :=
  C.inj (C.inv_spec ⟨u, hu, rfl⟩).1 hu (C.inv_spec ⟨u, hu, rfl⟩).2

lemma Collar.inv_circle {e : Plane} (he : e ∈ unitCircle) : C.inv e = e := by
  have := C.inv_Φ (C.circle he); rwa [Φ_circle D he] at this

end

end Rounding

end

section
-- from Scratch/RD8.lean

/-!
# Collar rounding, part 8: polar collar coordinates and the normal profile
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)

lemma planeNormSq_smul (c : ℝ) (v : Plane) : planeNormSq (c • v) = c ^ 2 * planeNormSq v := by
  simp [planeNormSq]; ring

lemma planeNormSq_nz {v : Plane} (hv : planeNormSq v ≠ 0) : planeNormSq (nz v) = 1 := by
  have hpos : 0 < planeNormSq v := lt_of_le_of_ne (by simp [planeNormSq]; positivity) (Ne.symm hv)
  rw [nz, planeNormSq_smul, inv_pow, Real.sq_sqrt hpos.le, inv_mul_cancel₀ hv]

lemma planeNormSq_nonneg (v : Plane) : 0 ≤ planeNormSq v := by simp [planeNormSq]; positivity

/-- Polar description of the inverse collar chart. -/
lemma Collar.inv_polar {z : Plane} (hz : z ∈ Φ D '' C.U) (hz0 : planeNormSq z ≠ 0) :
    planeNormSq (C.inv z) = Real.sqrt (planeNormSq z) ∧
      Pn D (C.inv z) = (Real.sqrt (planeNormSq z))⁻¹ • z := by
  obtain ⟨hu, hΦ⟩ := C.inv_spec hz
  set u := C.inv z
  have hP : planeNormSq (P D u) ≠ 0 := by
    intro h
    have : Pn D u = 0 := by
      simp only [Pn, nz, h, Real.sqrt_zero, inv_zero, zero_smul]
    rw [Φ, this, smul_zero] at hΦ
    rw [← hΦ] at hz0; simp [planeNormSq] at hz0
  have hn := planeNormSq_nz hP
  have hsq : planeNormSq z = planeNormSq u ^ 2 := by
    rw [← hΦ, Φ, planeNormSq_smul, show Pn D u = nz (P D u) from rfl, hn, mul_one]
  have hr : planeNormSq u = Real.sqrt (planeNormSq z) := by
    rw [hsq, Real.sqrt_sq (planeNormSq_nonneg u)]
  refine ⟨hr, ?_⟩
  have hu0 : planeNormSq u ≠ 0 := by intro h; rw [hsq, h] at hz0; simp at hz0
  rw [← hr, ← hΦ, Φ, smul_smul, inv_mul_cancel₀ hu0, one_smul]

/-- The normal profile along collar slices. -/
def Collar.F (z : Plane) : Plane := N D (C.inv z)

lemma Collar.F_circle {e : Plane} (he : e ∈ unitCircle) : C.F e = 0 := by
  rw [Collar.F, C.inv_circle he, N_circle D he]

end

end Rounding

end

section
-- from Scratch/RD10.lean

/-!
# Collar rounding, part 10: uniform first-order estimates for the normal profile
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)

lemma norm_le_one_of_circle {x : Plane} (hx : x ∈ unitCircle) : ‖x‖ ≤ 1 := by
  have h1 : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun i => ?_
  rw [Real.norm_eq_abs]
  fin_cases i
  · simp; nlinarith [sq_nonneg (x 1), sq_abs (x 0), abs_nonneg (x 0)]
  · simp; nlinarith [sq_nonneg (x 0), sq_abs (x 1), abs_nonneg (x 1)]

end

end Rounding

end

section
-- from Scratch/RD11.lean

/-!
# Collar rounding, part 11: lower bounds and monotonicity of the normal radius
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)

/-- Euclidean inner product on the plane. -/
def pdot (a b : Plane) : ℝ := a 0 * b 0 + a 1 * b 1

lemma sq_norm_le_planeNormSq (a : Plane) : ‖a‖ ^ 2 ≤ planeNormSq a := by
  have h0 : ‖a‖ ≤ Real.sqrt (planeNormSq a) :=
    (pi_norm_le_iff_of_nonneg (Real.sqrt_nonneg _)).2 fun i => by
      rw [Real.norm_eq_abs]
      fin_cases i
      · exact Real.abs_le_sqrt (by simp [planeNormSq]; nlinarith [sq_nonneg (a 1)])
      · exact Real.abs_le_sqrt (by simp [planeNormSq]; nlinarith [sq_nonneg (a 0)])
  calc ‖a‖ ^ 2 ≤ Real.sqrt (planeNormSq a) ^ 2 := by gcongr
    _ = planeNormSq a := Real.sq_sqrt (planeNormSq_nonneg a)

end

end Rounding

end

section
-- from Scratch/RD12.lean

/-!
# Collar rounding, part 12: the normal radius is strictly monotone along collar slices
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} (C : Collar D)

/-- Data for the slice-wise monotonicity of the normal radius. -/
structure SliceData where
  δ : ℝ
  m : ℝ
  hδ : 0 < δ
  hδ1 : δ < 1
  hm : 0 < m
  C1 : ∀ x ∈ unitCircle, ∀ r ∈ Icc (1 - δ) 1, ContDiffAt ℝ 1 C.F (r • x)
  lower : ∀ x ∈ unitCircle, ∀ r ∈ Icc (1 - δ) 1, (1 - r) * m ≤ ‖C.F (r • x)‖
  deriv_neg : ∀ x ∈ unitCircle, ∀ r ∈ Ico (1 - δ) 1, pdot (C.F (r • x)) (fderiv ℝ C.F (r • x) x) < 0

end

end Rounding

end

section
-- from Scratch/RD13.lean

/-!
# Collar rounding, part 13: level sets of the normal radius along slices
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} (S : SliceData C)

/-- The squared normal radius along a slice. -/
def gsl (x : Plane) (r : ℝ) : ℝ := planeNormSq (C.F (r • x))

lemma gsl_one {x : Plane} (hx : x ∈ unitCircle) : gsl (C := C) x 1 = 0 := by
  simp [gsl, C.F_circle hx, planeNormSq]

namespace SliceData

lemma gsl_hasDerivAt {x : Plane} (hx : x ∈ unitCircle) {r : ℝ} (hr : r ∈ Icc (1 - S.δ) 1) :
    HasDerivAt (gsl (C := C) x) (2 * pdot (C.F (r • x)) (fderiv ℝ C.F (r • x) x)) r := by
  have hF := ((S.C1 x hx r hr).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => r • x) x r := by simpa using (hasDerivAt_id r).smul_const x
  have h1 := hF.comp_hasDerivAt r hline
  have h2 := ((planeNormSq_contDiff.differentiable (by simp)) (C.F (r • x))).hasFDerivAt
  have h3 := h2.comp_hasDerivAt r h1
  have e : fderiv ℝ planeNormSq (C.F (r • x)) (fderiv ℝ C.F (r • x) x) =
      2 * pdot (C.F (r • x)) (fderiv ℝ C.F (r • x) x) := by
    rw [fderiv_planeNormSq_apply]; rfl
  rw [← e]; exact h3

lemma gsl_strictAnti {x : Plane} (hx : x ∈ unitCircle) :
    StrictAntiOn (gsl (C := C) x) (Icc (1 - S.δ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun r hr => (S.gsl_hasDerivAt hx hr).continuousAt.continuousWithinAt) ?_
  intro r hr
  rw [interior_Icc] at hr
  rw [(S.gsl_hasDerivAt hx (Ioo_subset_Icc_self hr)).deriv]
  have := S.deriv_neg x hx r ⟨hr.1.le, hr.2⟩
  linarith

/-- The maximal level. -/
def σmax : ℝ := (S.δ * S.m) ^ 2

lemma σmax_pos : 0 < S.σmax := by have := S.hδ; have := S.hm; unfold σmax; positivity

lemma gsl_inner {x : Plane} (hx : x ∈ unitCircle) : S.σmax ≤ gsl (C := C) x (1 - S.δ) := by
  have h := S.lower x hx (1 - S.δ) ⟨le_rfl, by linarith [S.hδ]⟩
  have h2 := sq_norm_le_planeNormSq (C.F ((1 - S.δ) • x))
  unfold σmax gsl
  rw [show 1 - (1 - S.δ) = S.δ by ring] at h
  have : 0 ≤ S.δ * S.m := by have := S.hδ; have := S.hm; positivity
  nlinarith

/-- Existence and uniqueness of the level point. -/
lemma lev_existsUnique {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Icc 0 S.σmax) :
    ∃! r, r ∈ Icc (1 - S.δ) 1 ∧ gsl (C := C) x r = σ := by
  have hcont : ContinuousOn (gsl (C := C) x) (Icc (1 - S.δ) 1) := fun r hr =>
    (S.gsl_hasDerivAt hx hr).continuousAt.continuousWithinAt
  obtain ⟨r, hr, hre⟩ := intermediate_value_Icc' (by linarith [S.hδ] : 1 - S.δ ≤ 1) hcont
    ⟨by rw [gsl_one hx]; exact hσ.1, le_trans hσ.2 (S.gsl_inner hx)⟩
  refine ⟨r, ⟨hr, hre⟩, fun r' ⟨hr', hre'⟩ => ?_⟩
  exact (S.gsl_strictAnti hx).injOn hr' hr (hre'.trans hre.symm)

open Classical in
/-- The level point: the slice radius where the squared normal radius equals `σ`. -/
def lev (x : Plane) (σ : ℝ) : ℝ :=
  if h : x ∈ unitCircle ∧ σ ∈ Icc 0 S.σmax then (S.lev_existsUnique h.1 h.2).exists.choose else 1

lemma lev_spec {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Icc 0 S.σmax) :
    S.lev x σ ∈ Icc (1 - S.δ) 1 ∧ gsl (C := C) x (S.lev x σ) = σ := by
  rw [lev, dif_pos ⟨hx, hσ⟩]; exact (S.lev_existsUnique hx hσ).exists.choose_spec

lemma lev_eq {x : Plane} (hx : x ∈ unitCircle) {σ r : ℝ} (hσ : σ ∈ Icc 0 S.σmax)
    (hr : r ∈ Icc (1 - S.δ) 1) (he : gsl (C := C) x r = σ) : S.lev x σ = r :=
  (S.lev_existsUnique hx hσ).unique (S.lev_spec hx hσ) ⟨hr, he⟩

lemma lev_anti {x : Plane} (hx : x ∈ unitCircle) {σ₁ σ₂ : ℝ} (h1 : σ₁ ∈ Icc 0 S.σmax)
    (h2 : σ₂ ∈ Icc 0 S.σmax) (h : σ₁ ≤ σ₂) : S.lev x σ₂ ≤ S.lev x σ₁ := by
  obtain ⟨hr1, hg1⟩ := S.lev_spec hx h1
  obtain ⟨hr2, hg2⟩ := S.lev_spec hx h2
  by_contra hc; push Not at hc
  have := (S.gsl_strictAnti hx) hr1 hr2 hc
  linarith

/-- Continuity of the level point at interior levels. -/
lemma lev_continuousAt {x : Plane} (hx : x ∈ unitCircle) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo 0 S.σmax) :
    ContinuousAt (S.lev x) σ₀ := by
  set f : ℝ → ℝ := fun σ => -S.lev x σ
  have hmono : MonotoneOn f (Ioo 0 S.σmax) := fun σ₁ h1 σ₂ h2 h => by
    simp only [f, neg_le_neg_iff]
    exact S.lev_anti hx (Ioo_subset_Icc_self h1) (Ioo_subset_Icc_self h2) h
  set rs := S.lev x S.σmax
  obtain ⟨hrs, hgs⟩ := S.lev_spec hx ⟨S.σmax_pos.le, le_rfl⟩
  have himg : f '' Ioo 0 S.σmax = Ioo (-1) (-rs) := by
    ext y; constructor
    · rintro ⟨σ, hσ, rfl⟩
      obtain ⟨hr, hg⟩ := S.lev_spec hx (Ioo_subset_Icc_self hσ)
      have h1 : S.lev x σ < 1 := by
        rcases eq_or_lt_of_le hr.2 with e | h
        · rw [e, gsl_one hx] at hg; linarith [hσ.1]
        · exact h
      have h2 : rs < S.lev x σ := by
        rcases eq_or_lt_of_le (S.lev_anti hx (Ioo_subset_Icc_self hσ)
          ⟨S.σmax_pos.le, le_rfl⟩ hσ.2.le) with e | h
        · rw [← e] at hg; linarith [hσ.2]
        · exact h
      exact ⟨by simp only [f]; linarith, by simp only [f]; linarith⟩
    · rintro ⟨h1, h2⟩
      set r := -y
      have hr : r ∈ Icc (1 - S.δ) 1 := ⟨by linarith [hrs.1], by linarith⟩
      set σ := gsl (C := C) x r
      have hσ1 : 0 < σ := by
        have := (S.gsl_strictAnti hx) hr ⟨by linarith [S.hδ], le_rfl⟩ (by linarith : r < 1)
        rw [gsl_one hx] at this; exact this
      have hσ2 : σ < S.σmax := by
        have := (S.gsl_strictAnti hx) hrs hr (by linarith : rs < r)
        rw [hgs] at this; exact this
      refine ⟨σ, ⟨hσ1, hσ2⟩, ?_⟩
      simp only [f]
      rw [S.lev_eq hx ⟨hσ1.le, hσ2.le⟩ hr rfl]; ring
  have hcont : ContinuousAt f σ₀ := by
    refine continuousAt_of_monotoneOn_of_image_mem_nhds hmono (Ioo_mem_nhds hσ₀.1 hσ₀.2) ?_
    rw [himg]
    refine Ioo_mem_nhds ?_ ?_
    · obtain ⟨hr, hg⟩ := S.lev_spec hx (Ioo_subset_Icc_self hσ₀)
      have : S.lev x σ₀ < 1 := by
        rcases eq_or_lt_of_le hr.2 with e | h
        · rw [e, gsl_one hx] at hg; linarith [hσ₀.1]
        · exact h
      simp only [f]; linarith
    · obtain ⟨hr, hg⟩ := S.lev_spec hx (Ioo_subset_Icc_self hσ₀)
      have : rs < S.lev x σ₀ := by
        rcases eq_or_lt_of_le (S.lev_anti hx (Ioo_subset_Icc_self hσ₀)
          ⟨S.σmax_pos.le, le_rfl⟩ hσ₀.2.le) with e | h
        · rw [← e] at hg; linarith [hσ₀.2]
        · exact h
      simp only [f]; linarith
  have : S.lev x = fun σ => -f σ := funext fun σ => by simp [f]
  rw [this]; exact hcont.neg

end SliceData

end

end Rounding

end

section
-- from Scratch/RD14.lean

/-!
# Collar rounding, part 14: the disk side of the collar, and disjointness of the two sheets
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}

variable (C : Collar D)

/-- Tube coordinates reconstruct the disk. -/
lemma Tm_Q {u : Plane} (hu : D.disk u ∈ Tm D.disk '' (tube D).U) :
    Tm D.disk (Q D u) = D.disk u ∧ Q D u ∈ (tube D).U := by
  obtain ⟨q, hq, hqu⟩ := hu
  have : Q D u = q := by rw [Q, ← hqu, (tube D).left q hq]
  rw [this]; exact ⟨hqu, hq⟩

/-- On the disk the slice coordinate is a unit vector. -/
lemma P_unit {u : Plane} (hu : u ∈ closedUnitDisk) (ht : D.disk u ∈ Tm D.disk '' (tube D).U) :
    planeNormSq (P D u) = 1 := by
  obtain ⟨h1, h2⟩ := Tm_Q ht
  have := Tm_nrm (tknot D) ((tube D).shell_ne h2)
  rw [h1, (mem_sphere_iff _).1 (D.sphere u hu)] at this
  exact this.symm

lemma nz_of_unit {v : Plane} (hv : planeNormSq v = 1) : nz v = v := by
  rw [nz, hv, Real.sqrt_one, inv_one, one_smul]

/-- Polar description of collar points on the disk side. -/
lemma collar_point {x : Plane} (hx : x ∈ unitCircle) {r : ℝ} (hr0 : 0 < r) (hr1 : r ≤ 1)
    (hz : r • x ∈ Φ D '' C.U) (ht : D.disk (C.inv (r • x)) ∈ Tm D.disk '' (tube D).U) :
    C.inv (r • x) ∈ closedUnitDisk ∧ P D (C.inv (r • x)) = x := by
  have hpn : planeNormSq (r • x) = r ^ 2 := by
    rw [planeNormSq_smul, show planeNormSq x = 1 from hx, mul_one]
  have hz0 : planeNormSq (r • x) ≠ 0 := by rw [hpn]; positivity
  obtain ⟨h1, h2⟩ := C.inv_polar hz hz0
  rw [hpn, Real.sqrt_sq hr0.le] at h1 h2
  have hdisk : C.inv (r • x) ∈ closedUnitDisk := by
    show planeNormSq (C.inv (r • x)) ≤ 1; rw [h1]; exact hr1
  refine ⟨hdisk, ?_⟩
  have hu := P_unit hdisk ht
  have : Pn D (C.inv (r • x)) = P D (C.inv (r • x)) := nz_of_unit hu
  rw [← this, h2, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]

/-- The two sheets of `D ∪ -D` have different normal vectors at every positive level. -/
theorem sheets_disjoint {x : Plane} (hx : x ∈ unitCircle) {r r' : ℝ} (hr0 : 0 < r) (hr1 : r < 1)
    (hr0' : 0 < r') (hr1' : r' ≤ 1)
    (hz : r • x ∈ Φ D '' C.U) (ht : D.disk (C.inv (r • x)) ∈ Tm D.disk '' (tube D).U)
    (hz' : r' • (-x) ∈ Φ D '' C.U) (ht' : D.disk (C.inv (r' • (-x))) ∈ Tm D.disk '' (tube D).U) :
    C.F (r' • (-x)) ≠ C.F (r • x) := by
  intro heq
  have hx' : -x ∈ unitCircle := neg_unitCircle hx
  obtain ⟨hd1, hP1⟩ := collar_point C hx hr0 hr1.le hz ht
  obtain ⟨hd2, hP2⟩ := collar_point C hx' hr0' hr1' hz' ht'
  set u₁ := C.inv (r • x)
  set u₂ := C.inv (r' • (-x))
  obtain ⟨hT1, hQ1⟩ := Tm_Q ht
  obtain ⟨hT2, hQ2⟩ := Tm_Q ht'
  -- `Q u₂ = σq (Q u₁)`
  have hQ : Q D u₂ = σq (Q D u₁) := by
    have h1 : pP (Q D u₁) = x := hP1
    have h2 : pP (Q D u₂) = -x := hP2
    have hn : N D u₂ = N D u₁ := heq
    ext i; fin_cases i
    · have := congrFun h2 0; have h1' := congrFun h1 0
      simp [pP] at this h1'; simp [σq, this, h1']
    · have := congrFun h2 1; have h1' := congrFun h1 1
      simp [pP] at this h1'; simp [σq, this, h1']
    · have := congrFun hn 0; simp [N] at this; simp [σq, this]
    · have := congrFun hn 1; simp [N] at this; simp [σq, this]
  have hanti : D.disk u₂ = -D.disk u₁ := by
    rw [← hT2, hQ, Tm_σq (tknot D) ((tube D).shell_ne hQ1), hT1]
  have := (D.antipodal_fibers u₂ hd2 u₁ hd1).1 hanti
  -- then `u₁` is on the circle, so its radius is `1`
  have hcirc : planeNormSq u₁ = 1 := this.2.1
  have hpn : planeNormSq (r • x) = r ^ 2 := by
    rw [planeNormSq_smul, show planeNormSq x = 1 from hx, mul_one]
  have hz0 : planeNormSq (r • x) ≠ 0 := by rw [hpn]; positivity
  have := (C.inv_polar hz hz0).1
  rw [hcirc, hpn, Real.sqrt_sq hr0.le] at this
  linarith

end

end Rounding

end

section
-- from Scratch/RD15.lean

/-!
# Collar rounding, part 15: the reference gap and the target direction

At a fixed positive level `σ_b`, compare the normal vectors of the two sheets `D` and `-D` in the
same slice. Their ratio is a unit complex number different from `1`; `Γ = arg(-ratio)` is odd in
the slice and `τ = dir · e^{iΓ/2}` is odd as well.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Real
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

/-- Slice data together with the tube condition. -/
structure CollarData (C : Collar D) extends SliceData C where
  tube : ∀ x ∈ unitCircle, ∀ r ∈ Icc (1 - δ) 1,
    r • x ∈ Φ D '' C.U ∧ D.disk (C.inv (r • x)) ∈ Tm D.disk '' (tube D).U

namespace CollarData

variable (T : CollarData C)

/-- The level point of the sheet `D` in slice `x` at level `σ`. -/
def pt (x : Plane) (σ : ℝ) : Plane := C.F (T.lev x σ • x)

lemma pt_planeNormSq {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Icc 0 T.σmax) :
    planeNormSq (T.pt x σ) = σ := (T.lev_spec hx hσ).2

lemma lev_lt_one {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    T.lev x σ < 1 := by
  obtain ⟨hr, hg⟩ := T.lev_spec hx (Ioc_subset_Icc_self hσ)
  rcases eq_or_lt_of_le hr.2 with e | h
  · rw [e, gsl_one hx] at hg; linarith [hσ.1]
  · exact h

lemma lev_pos {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Icc 0 T.σmax) :
    0 < T.lev x σ := by
  have := (T.lev_spec hx hσ).1.1; linarith [T.hδ1]

/-- **The two sheets differ at every positive level.** -/
lemma pt_ne {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    T.pt (-x) σ ≠ T.pt x σ := by
  have hx' := neg_unitCircle hx
  have hσ' := Ioc_subset_Icc_self hσ
  obtain ⟨hr, -⟩ := T.lev_spec hx hσ'
  obtain ⟨hr', -⟩ := T.lev_spec hx' hσ'
  obtain ⟨hz, ht⟩ := T.tube x hx _ hr
  obtain ⟨hz', ht'⟩ := T.tube (-x) hx' _ hr'
  exact sheets_disjoint C hx (T.lev_pos hx hσ') (T.lev_lt_one hx hσ) (T.lev_pos hx' hσ')
    hr'.2 hz ht hz' ht'

/-- Complex coordinates. -/
def cz (v : Plane) : ℂ := DiskDyn.eC.symm v

lemma cz_normSq (v : Plane) : Complex.normSq (cz v) = planeNormSq v := by
  simp [cz, Complex.normSq_apply, planeNormSq, DiskDyn.eC_symm_re, DiskDyn.eC_symm_im]; ring

lemma cz_injective : Function.Injective cz := DiskDyn.eC.symm.injective

/-- The ratio of the two sheets. -/
def ratio (x : Plane) (σ : ℝ) : ℂ := cz (T.pt (-x) σ) / cz (T.pt x σ)

lemma pt_ne_zero {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    cz (T.pt x σ) ≠ 0 := by
  intro h
  have := congrArg Complex.normSq h
  rw [cz_normSq, T.pt_planeNormSq hx (Ioc_subset_Icc_self hσ), map_zero] at this
  linarith [hσ.1]

lemma abs_ratio {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    ‖T.ratio x σ‖ = 1 := by
  have h1 := T.pt_ne_zero hx hσ
  have hn : ∀ y ∈ unitCircle, ‖cz (T.pt y σ)‖ ^ 2 = σ := fun y hy => by
    rw [← Complex.normSq_eq_norm_sq, cz_normSq, T.pt_planeNormSq hy (Ioc_subset_Icc_self hσ)]
  have ha := hn x hx
  have hb := hn (-x) (neg_unitCircle hx)
  rw [ratio, norm_div]
  have hpa : 0 < ‖cz (T.pt x σ)‖ := norm_pos_iff.2 h1
  have : ‖cz (T.pt (-x) σ)‖ = ‖cz (T.pt x σ)‖ := by
    have h0 := norm_nonneg (cz (T.pt (-x) σ))
    nlinarith [sq_nonneg (‖cz (T.pt (-x) σ)‖ - ‖cz (T.pt x σ)‖),
      sq_nonneg (‖cz (T.pt (-x) σ)‖ + ‖cz (T.pt x σ)‖)]
  rw [this, div_self hpa.ne']

lemma ratio_ne_one {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    T.ratio x σ ≠ 1 := by
  intro h
  rw [ratio, div_eq_one_iff_eq (T.pt_ne_zero hx hσ)] at h
  exact T.pt_ne hx hσ (cz_injective h)

/-- `-ratio` lies in the slit plane. -/
lemma neg_ratio_slit {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    -T.ratio x σ ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff]
  by_contra hc
  push Not at hc
  obtain ⟨hre, him⟩ := hc
  have hz : (T.ratio x σ).im = 0 := by simpa using him
  have hre' : 0 ≤ (T.ratio x σ).re := by simpa using hre
  have hn := T.abs_ratio hx hσ
  have : T.ratio x σ = ((T.ratio x σ).re : ℂ) := Complex.ext (by simp) (by simp [hz])
  rw [this, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hre'] at hn
  apply T.ratio_ne_one hx hσ
  rw [this, hn]; simp

lemma ratio_neg {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    T.ratio (-x) σ = (T.ratio x σ)⁻¹ := by
  rw [ratio, ratio, neg_neg, inv_div]

/-- The rotation angle at level `σ`. -/
def Γ (σ : ℝ) (x : Plane) : ℝ := Complex.arg (-T.ratio x σ)

lemma Γ_neg {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    T.Γ σ (-x) = -T.Γ σ x := by
  have hs := T.neg_ratio_slit hx hσ
  rw [Γ, Γ, T.ratio_neg hx hσ, show -(T.ratio x σ)⁻¹ = (-T.ratio x σ)⁻¹ by rw [neg_inv],
    Complex.arg_inv]
  have : Complex.arg (-T.ratio x σ) ≠ π := by
    intro h; rw [Complex.arg_eq_pi_iff] at h
    exact (Complex.mem_slitPlane_iff.1 hs).elim (fun h' => by linarith [h.1])
      (fun h' => h' h.2)
  simp [this]

lemma abs_Γ_lt {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    |T.Γ σ x| < π := by
  have hs := T.neg_ratio_slit hx hσ
  rw [abs_lt]
  refine ⟨Complex.neg_pi_lt_arg _, lt_of_le_of_ne (Complex.arg_le_pi _) ?_⟩
  intro h; rw [Γ, Complex.arg_eq_pi_iff] at h
  exact (Complex.mem_slitPlane_iff.1 hs).elim (fun h' => by linarith [h.1]) (fun h' => h' h.2)

/-- The target direction (as a complex unit). -/
def τc (σ : ℝ) (x : Plane) : ℂ :=
  cz (T.pt x σ) / (‖cz (T.pt x σ)‖ : ℂ) * Complex.exp (((T.Γ σ x / 2 : ℝ) : ℂ) * Complex.I)

lemma τc_neg {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    T.τc σ (-x) = -T.τc σ x := by
  have h1 := T.pt_ne_zero hx hσ
  have hnr := T.abs_ratio hx hσ
  -- `cz (pt (-x)) = ratio · cz (pt x)` and `ratio = -e^{iΓ}`
  have hpt : cz (T.pt (-x) σ) = T.ratio x σ * cz (T.pt x σ) := by
    rw [ratio, div_mul_cancel₀ _ h1]
  have hnorm : ‖cz (T.pt (-x) σ)‖ = ‖cz (T.pt x σ)‖ := by rw [hpt, norm_mul, hnr, one_mul]
  have hrat : T.ratio x σ = -Complex.exp ((T.Γ σ x : ℂ) * Complex.I) := by
    have := Complex.norm_mul_exp_arg_mul_I (-T.ratio x σ)
    rw [norm_neg, hnr, Complex.ofReal_one, one_mul] at this
    rw [Γ, this, neg_neg]
  rw [τc, τc, hnorm, hpt, T.Γ_neg hx hσ, hrat]
  have hsplit : Complex.exp ((T.Γ σ x : ℂ) * Complex.I) =
      Complex.exp (((T.Γ σ x / 2 : ℝ) : ℂ) * Complex.I) *
        Complex.exp (((T.Γ σ x / 2 : ℝ) : ℂ) * Complex.I) := by
    rw [← Complex.exp_add]; congr 1; push_cast; ring
  have hneg : Complex.exp ((((-T.Γ σ x) / 2 : ℝ) : ℂ) * Complex.I) *
      Complex.exp (((T.Γ σ x / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
    rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
  rw [hsplit]
  calc -(Complex.exp (((T.Γ σ x / 2 : ℝ) : ℂ) * Complex.I) *
          Complex.exp (((T.Γ σ x / 2 : ℝ) : ℂ) * Complex.I)) * cz (T.pt x σ) /
        (‖cz (T.pt x σ)‖ : ℂ) * Complex.exp ((((-T.Γ σ x) / 2 : ℝ) : ℂ) * Complex.I)
      = -(cz (T.pt x σ) / (‖cz (T.pt x σ)‖ : ℂ) *
          Complex.exp (((T.Γ σ x / 2 : ℝ) : ℂ) * Complex.I)) *
          (Complex.exp ((((-T.Γ σ x) / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((T.Γ σ x / 2 : ℝ) : ℂ) * Complex.I)) := by ring
    _ = _ := by rw [hneg, mul_one]

lemma norm_τc {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    ‖T.τc σ x‖ = 1 := by
  have h1 := T.pt_ne_zero hx hσ
  rw [τc, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one, norm_div, Complex.norm_real,
    Real.norm_eq_abs, abs_norm, div_self (norm_ne_zero_iff.2 h1)]

end CollarData

end

end Rounding

end

section
-- from Scratch/RD16.lean

/-!
# Collar rounding, part 16: smoothness at interior collar points; a pointwise implicit function
theorem
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Planar

noncomputable section

/-- **Implicit function theorem for a time variable, pointwise version.** -/
lemma implicit_time' {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {F : ℝ × E → ℝ} {t₀ : ℝ} {w₀ : E} (hF : ContDiffAt ℝ ∞ F (t₀, w₀))
    (hd : fderiv ℝ F (t₀, w₀) (1, 0) ≠ 0) :
    ∃ τ : E → ℝ, ContDiffAt ℝ ∞ τ w₀ ∧ τ w₀ = t₀ ∧ ∀ᶠ w in 𝓝 w₀, F (τ w, w) = F (t₀, w₀) := by
  set Φ : ℝ × E → ℝ × E := fun p => (F p, p.2)
  set p₀ : ℝ × E := (t₀, w₀)
  have hΦ : ContDiffAt ℝ ∞ Φ p₀ := hF.prodMk contDiffAt_snd
  have hFd : HasFDerivAt F (fderiv ℝ F p₀) p₀ := (hF.differentiableAt (by simp)).hasFDerivAt
  set L : ℝ × E →L[ℝ] ℝ × E := (fderiv ℝ F p₀).prod (ContinuousLinearMap.snd ℝ ℝ E)
  have hΦd : HasFDerivAt Φ L p₀ := hFd.prodMk hasFDerivAt_snd
  have hinj : Function.Injective L := by
    refine (injective_iff_map_eq_zero L).2 ?_
    rintro ⟨a, b⟩ h
    simp only [L, ContinuousLinearMap.coe_coe, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_snd', Prod.mk_eq_zero] at h
    obtain ⟨h1, h2⟩ := h
    subst h2
    have : (a, (0 : E)) = a • ((1 : ℝ), (0 : E)) := by simp
    rw [this, map_smul, smul_eq_mul] at h1
    rcases mul_eq_zero.1 h1 with h | h
    · simp [h]
    · exact absurd h hd
  set e : (ℝ × E) ≃L[ℝ] (ℝ × E) :=
    (LinearEquiv.ofInjectiveEndo (L : ℝ × E →ₗ[ℝ] ℝ × E) hinj).toContinuousLinearEquiv
  have he : HasFDerivAt Φ (e : ℝ × E →L[ℝ] ℝ × E) p₀ := by
    have : (e : ℝ × E →L[ℝ] ℝ × E) = L := ContinuousLinearMap.ext fun v => rfl
    rw [this]; exact hΦd
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set P := hΦ.toOpenPartialHomeomorph Φ he hn
  have hPcoe : (P : ℝ × E → ℝ × E) = Φ := hΦ.toOpenPartialHomeomorph_coe he hn
  have hp₀ : p₀ ∈ P.source := hΦ.mem_toOpenPartialHomeomorph_source he hn
  have hsm : ContDiffAt ℝ ∞ P.symm (Φ p₀) := hΦ.to_localInverse he hn
  set τ : E → ℝ := fun w => (P.symm (F p₀, w)).1
  have hpath : ContDiffAt ℝ ∞ (fun w : E => ((F p₀, w) : ℝ × E)) w₀ :=
    (contDiffAt_const.prodMk contDiffAt_id)
  refine ⟨τ, ?_, ?_, ?_⟩
  · have : ContDiffAt ℝ ∞ P.symm ((fun w : E => ((F p₀, w) : ℝ × E)) w₀) := hsm
    exact contDiffAt_fst.comp w₀ (this.comp w₀ hpath)
  · show (P.symm (F p₀, w₀)).1 = t₀
    have : (F p₀, w₀) = P p₀ := by rw [hPcoe]
    rw [this, P.left_inv hp₀]
  · have htgt : P.target ∈ 𝓝 (F p₀, w₀) := by
      have : (F p₀, w₀) = P p₀ := by rw [hPcoe]
      rw [this]; exact P.open_target.mem_nhds (P.map_source hp₀)
    have hev := hpath.continuousAt.preimage_mem_nhds htgt
    filter_upwards [hev] with w hw
    have h1 := P.right_inv hw
    rw [hPcoe] at h1
    have h2 : (P.symm (F p₀, w)).2 = w := congrArg Prod.snd h1
    have h3 : F (P.symm (F p₀, w)) = F p₀ := congrArg Prod.fst h1
    have : ((τ w, w) : ℝ × E) = P.symm (F p₀, w) := by
      ext
      · rfl
      · exact h2.symm
    rw [this, h3]

end

end Planar

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K}

lemma Q_contDiffAt_int {u : Plane} (hu : u ∈ closedUnitDisk)
    (ht : D.disk u ∈ Tm D.disk '' (tube D).U) : ContDiffAt ℝ ∞ (Q D) u :=
  ((tube D).smooth _ ht).comp u (D.smooth u hu)

lemma P_contDiffAt_int {u : Plane} (hu : u ∈ closedUnitDisk)
    (ht : D.disk u ∈ Tm D.disk '' (tube D).U) : ContDiffAt ℝ ∞ (P D) u := by
  obtain ⟨L, hL⟩ := pP_linear
  have : P D = fun u => L (Q D u) := funext fun u => hL _
  rw [this]; exact L.contDiff.contDiffAt.comp u (Q_contDiffAt_int hu ht)

lemma Φ_contDiffAt_int {u : Plane} (hu : u ∈ closedUnitDisk)
    (ht : D.disk u ∈ Tm D.disk '' (tube D).U) : ContDiffAt ℝ ∞ (Φ D) u := by
  have hP := P_contDiffAt_int hu ht
  have hpos : planeNormSq (P D u) ≠ 0 := by rw [P_unit hu ht]; norm_num
  have hn : ContDiffAt ℝ ∞ (fun u => planeNormSq (P D u)) u :=
    planeNormSq_contDiff.contDiffAt.comp u hP
  have hsne : Real.sqrt (planeNormSq (P D u)) ≠ 0 := by rw [P_unit hu ht, Real.sqrt_one]; norm_num
  have hPn : ContDiffAt ℝ ∞ (Pn D) u := ((hn.sqrt hpos).inv hsne).smul hP
  exact planeNormSq_contDiff.contDiffAt.smul hPn

variable (C : Collar D)

/-- The inverse collar chart is smooth at images of disk points of the collar. -/
lemma Collar.inv_contDiffAt_int {u : Plane} (huU : u ∈ C.U) (hu : u ∈ closedUnitDisk)
    (ht : D.disk u ∈ Tm D.disk '' (tube D).U) : ContDiffAt ℝ ∞ C.inv (Φ D u) := by
  obtain ⟨-, h2⟩ := C.good huU
  set L : Plane ≃L[ℝ] Plane :=
    (LinearEquiv.ofInjectiveEndo (fderiv ℝ (Φ D) u : Plane →ₗ[ℝ] Plane) h2).toContinuousLinearEquiv
  have hL : (L : Plane →L[ℝ] Plane) = fderiv ℝ (Φ D) u := ContinuousLinearMap.ext fun v => rfl
  have hsm := Φ_contDiffAt_int hu ht
  have hd : HasFDerivAt (Φ D) (L : Plane →L[ℝ] Plane) u := by
    rw [hL]; exact (hsm.differentiableAt (by simp)).hasFDerivAt
  have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
  set H := hsm.toOpenPartialHomeomorph (Φ D) hd hn
  have hes : u ∈ H.source := hsm.mem_toOpenPartialHomeomorph_source hd hn
  have hloc := hsm.to_localInverse hd hn
  have hHe : (H : Plane → Plane) = Φ D := hsm.toOpenPartialHomeomorph_coe hd hn
  have hev : C.inv =ᶠ[𝓝 (Φ D u)] H.symm := by
    have hnb : H '' (C.U ∩ H.source) ∈ 𝓝 (H u) :=
      (H.isOpen_image_of_subset_source (C.isOpen.inter H.open_source) inter_subset_right).mem_nhds
        ⟨u, ⟨huU, hes⟩, rfl⟩
    rw [hHe] at hnb
    filter_upwards [hnb] with z hz
    obtain ⟨v, hv, rfl⟩ := hz
    have : H.symm (H v) = v := H.left_inv hv.2
    rw [hHe] at this
    rw [this]
    exact C.inv_Φ hv.1
  exact hloc.congr_of_eventuallyEq hev

/-- The normal profile is smooth at disk-side collar points. -/
lemma Collar.F_contDiffAt_int {z : Plane} (hz : z ∈ Φ D '' C.U)
    (hd : C.inv z ∈ closedUnitDisk) (ht : D.disk (C.inv z) ∈ Tm D.disk '' (tube D).U) :
    ContDiffAt ℝ ∞ C.F z := by
  obtain ⟨huU, hΦ⟩ := C.inv_spec hz
  have hinv := C.inv_contDiffAt_int huU hd ht
  rw [hΦ] at hinv
  have hN : ContDiffAt ℝ ∞ (N D) (C.inv z) := by
    have hQ := Q_contDiffAt_int hd ht
    refine contDiffAt_pi.2 fun i => ?_
    fin_cases i
    · exact (contDiff_apply ℝ ℝ (2 : Fin 4)).contDiffAt.comp _ hQ
    · exact (contDiff_apply ℝ ℝ (3 : Fin 4)).contDiffAt.comp _ hQ
  exact hN.comp z hinv

end

end Rounding

end

section
-- from Scratch/RD17.lean

/-!
# Collar rounding, part 17: the reference data are smooth in the slice
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

lemma nz_contDiffAt {x : Plane} (hx : planeNormSq x ≠ 0) : ContDiffAt ℝ ∞ nz x := by
  have hpos : 0 < planeNormSq x := lt_of_le_of_ne (planeNormSq_nonneg x) (Ne.symm hx)
  have h1 : ContDiffAt ℝ ∞ (fun v => Real.sqrt (planeNormSq v)) x :=
    planeNormSq_contDiff.contDiffAt.sqrt hx
  exact (h1.inv (Real.sqrt_pos.2 hpos).ne').smul contDiffAt_id

lemma nz_circle {x : Plane} (hx : x ∈ unitCircle) : nz x = x := nz_of_unit hx

lemma nz_mem {x : Plane} (hx : planeNormSq x ≠ 0) : nz x ∈ unitCircle := planeNormSq_nz hx

lemma nz_neg (x : Plane) : nz (-x) = -nz x := by
  simp [nz, planeNormSq]

namespace CollarData

variable (T : CollarData C) {σb : ℝ} (hσb : σb ∈ Ioo 0 T.σmax)
include hσb

lemma lev_mem_Ioo {x : Plane} (hx : x ∈ unitCircle) : T.lev x σb ∈ Ioo (1 - T.δ) 1 := by
  have hσ : σb ∈ Icc 0 T.σmax := Ioo_subset_Icc_self hσb
  obtain ⟨hr, hg⟩ := T.lev_spec hx hσ
  refine ⟨lt_of_le_of_ne hr.1 fun e => ?_, T.lev_lt_one hx ⟨hσb.1, hσb.2.le⟩⟩
  have := T.gsl_inner hx
  rw [← e] at hg
  linarith [hσb.2]

/-- The level map in the slice is smooth (radially extended). -/
lemma levS_contDiffAt {x₀ : Plane} (hx₀ : x₀ ∈ unitCircle) :
    ContDiffAt ℝ ∞ (fun z => T.lev (nz z) σb) x₀ := by
  have hx₀n : planeNormSq x₀ ≠ 0 := by rw [show planeNormSq x₀ = 1 from hx₀]; norm_num
  set r₀ := T.lev x₀ σb
  have hr₀ := T.lev_mem_Ioo hσb hx₀
  have hr₀I : r₀ ∈ Icc (1 - T.δ) 1 := ⟨hr₀.1.le, hr₀.2.le⟩
  obtain ⟨hz, ht⟩ := T.tube x₀ hx₀ r₀ hr₀I
  obtain ⟨hd, -⟩ := collar_point C hx₀ (by linarith [T.hδ1, hr₀.1]) hr₀.2.le hz ht
  have hF := C.F_contDiffAt_int hz hd ht
  set H : ℝ × Plane → ℝ := fun p => planeNormSq (C.F (p.1 • nz p.2)) - σb
  have hpath : ContDiffAt ℝ ∞ (fun p : ℝ × Plane => p.1 • nz p.2) (r₀, x₀) :=
    contDiffAt_fst.smul (ContDiffAt.comp (g := nz) (f := fun p : ℝ × Plane => p.2) (r₀, x₀)
      (nz_contDiffAt hx₀n) contDiffAt_snd)
  have hH : ContDiffAt ℝ ∞ H (r₀, x₀) := by
    have h1 : ContDiffAt ℝ ∞ C.F ((fun p : ℝ × Plane => p.1 • nz p.2) (r₀, x₀)) := by
      simp only [nz_circle hx₀]; exact hF
    exact (planeNormSq_contDiff.contDiffAt.comp _ (ContDiffAt.comp (g := C.F)
      (f := fun p : ℝ × Plane => p.1 • nz p.2) (r₀, x₀) h1 hpath)).sub contDiffAt_const
  -- the `r`-derivative is negative
  have hd' : fderiv ℝ H (r₀, x₀) (1, 0) ≠ 0 := by
    have hline : HasDerivAt (fun r : ℝ => ((r, x₀) : ℝ × Plane)) ((1 : ℝ), (0 : Plane)) r₀ :=
      (hasDerivAt_id r₀).prodMk (hasDerivAt_const r₀ x₀)
    have h1 := ((hH.differentiableAt (by simp)).hasFDerivAt).comp_hasDerivAt r₀ hline
    have h2 : HasDerivAt (fun r => H (r, x₀)) (2 * pdot (C.F (r₀ • x₀)) (fderiv ℝ C.F (r₀ • x₀) x₀))
        r₀ := by
      have := (T.gsl_hasDerivAt hx₀ hr₀I).sub_const σb
      have e : (fun r => H (r, x₀)) = fun r => gsl (C := C) x₀ r - σb := by
        funext r; simp only [H, gsl, nz_circle hx₀]
      rw [e]; exact this
    have := h1.unique h2
    rw [this]
    have := T.deriv_neg x₀ hx₀ r₀ ⟨hr₀.1.le, hr₀.2⟩
    linarith
  obtain ⟨τ, hτ, hτ0, hev⟩ := Planar.implicit_time' hH hd'
  refine hτ.congr_of_eventuallyEq ?_
  have hH0 : H (r₀, x₀) = 0 := by
    simp only [H, nz_circle hx₀]
    have := (T.lev_spec hx₀ (Ioo_subset_Icc_self hσb)).2
    simp only [gsl] at this; rw [this]; ring
  -- `τ` stays in the interior of the slice interval near `x₀`
  have hτc := hτ.continuousAt
  have hev2 : ∀ᶠ z in 𝓝 x₀, τ z ∈ Ioo (1 - T.δ) 1 := by
    have : τ x₀ ∈ Ioo (1 - T.δ) 1 := by rw [hτ0]; exact hr₀
    exact hτc.eventually (isOpen_Ioo.mem_nhds this)
  have hev3 : ∀ᶠ z in 𝓝 x₀, planeNormSq z ≠ 0 :=
    (planeNormSq_contDiff.continuous.continuousAt).eventually (isOpen_ne.mem_nhds hx₀n)
  filter_upwards [hev, hev2, hev3] with z hz1 hz2 hz3
  rw [hH0] at hz1
  have hzc := nz_mem hz3
  apply T.lev_eq hzc (Ioo_subset_Icc_self hσb) ⟨hz2.1.le, hz2.2.le⟩
  simp only [H] at hz1
  simp only [gsl]; linarith

end CollarData

end

end Rounding

end

section
-- from Scratch/RD18.lean

/-!
# Collar rounding, part 18: smoothness of the rotation angle and the target direction
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

namespace CollarData

variable (T : CollarData C) (σb : ℝ)

/-- Radially extended level point. -/
def ptS (z : Plane) : Plane := C.F (T.lev (nz z) σb • nz z)
/-- Radially extended ratio. -/
def ratioS (z : Plane) : ℂ := cz (T.ptS σb (-z)) / cz (T.ptS σb z)
/-- Radially extended rotation angle. -/
def ΓS (z : Plane) : ℝ := Complex.arg (-T.ratioS σb z)
/-- Radially extended target direction. -/
def τS (z : Plane) : ℂ :=
  cz (T.ptS σb z) / (‖cz (T.ptS σb z)‖ : ℂ) * Complex.exp (((T.ΓS σb z / 2 : ℝ) : ℂ) * Complex.I)

variable {T σb}

lemma ptS_circle {x : Plane} (hx : x ∈ unitCircle) : T.ptS σb x = T.pt x σb := by
  simp [ptS, pt, nz_circle hx]

lemma ratioS_circle {x : Plane} (hx : x ∈ unitCircle) : T.ratioS σb x = T.ratio x σb := by
  simp [ratioS, ratio, ptS_circle hx, ptS_circle (neg_unitCircle hx)]

lemma ΓS_circle {x : Plane} (hx : x ∈ unitCircle) : T.ΓS σb x = T.Γ σb x := by
  simp [ΓS, Γ, ratioS_circle hx]

lemma τS_circle {x : Plane} (hx : x ∈ unitCircle) : T.τS σb x = T.τc σb x := by
  simp [τS, τc, ptS_circle hx, ΓS_circle hx]

lemma arg_contDiffAt {w : ℂ} (hw : w ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ Complex.arg w := by
  have hlog : ContDiffAt ℝ ∞ Complex.log w :=
    (Complex.contDiffAt_log hw).restrict_scalars ℝ
  have : Complex.arg = fun z => (Complex.log z).im := funext fun z => (Complex.log_im z).symm
  rw [this]
  exact Complex.imCLM.contDiff.contDiffAt.comp w hlog

variable (hσb : σb ∈ Ioo 0 T.σmax)
include hσb

lemma ptS_contDiffAt {x₀ : Plane} (hx₀ : x₀ ∈ unitCircle) : ContDiffAt ℝ ∞ (T.ptS σb) x₀ := by
  have hx₀n : planeNormSq x₀ ≠ 0 := by rw [show planeNormSq x₀ = 1 from hx₀]; norm_num
  have hr₀ := T.lev_mem_Ioo hσb hx₀
  have hr₀I : T.lev x₀ σb ∈ Icc (1 - T.δ) 1 := ⟨hr₀.1.le, hr₀.2.le⟩
  obtain ⟨hz, ht⟩ := T.tube x₀ hx₀ _ hr₀I
  obtain ⟨hd, -⟩ := collar_point C hx₀ (by linarith [T.hδ1, hr₀.1]) hr₀.2.le hz ht
  have hF := C.F_contDiffAt_int hz hd ht
  have hin : ContDiffAt ℝ ∞ (fun z => T.lev (nz z) σb • nz z) x₀ :=
    (T.levS_contDiffAt hσb hx₀).smul (nz_contDiffAt hx₀n)
  have h1 : ContDiffAt ℝ ∞ C.F ((fun z => T.lev (nz z) σb • nz z) x₀) := by
    simp only [nz_circle hx₀]; exact hF
  exact ContDiffAt.comp (g := C.F) x₀ h1 hin

lemma ratioS_contDiffAt {x₀ : Plane} (hx₀ : x₀ ∈ unitCircle) :
    ContDiffAt ℝ ∞ (T.ratioS σb) x₀ := by
  have hσ : σb ∈ Ioc 0 T.σmax := ⟨hσb.1, hσb.2.le⟩
  have h1 := ptS_contDiffAt hσb hx₀
  have h2 : ContDiffAt ℝ ∞ (fun z => T.ptS σb (-z)) x₀ := by
    have := ptS_contDiffAt hσb (neg_unitCircle hx₀)
    rw [← neg_neg x₀] at this
    exact ContDiffAt.comp (g := T.ptS σb) x₀ (by simpa using this) contDiff_neg.contDiffAt
  have hcz : ContDiff ℝ ∞ cz := DiskDyn.eC.symm.contDiff
  have hne : cz (T.ptS σb x₀) ≠ 0 := by rw [ptS_circle hx₀]; exact T.pt_ne_zero hx₀ hσ
  have e : T.ratioS σb = fun z => cz (T.ptS σb (-z)) * (cz (T.ptS σb z))⁻¹ :=
    funext fun z => div_eq_mul_inv _ _
  rw [e]
  exact (hcz.contDiffAt.comp x₀ h2).mul ((hcz.contDiffAt.comp x₀ h1).inv hne)

lemma ΓS_contDiffAt {x₀ : Plane} (hx₀ : x₀ ∈ unitCircle) : ContDiffAt ℝ ∞ (T.ΓS σb) x₀ := by
  have hσ : σb ∈ Ioc 0 T.σmax := ⟨hσb.1, hσb.2.le⟩
  have hs : -T.ratioS σb x₀ ∈ Complex.slitPlane := by
    rw [ratioS_circle hx₀]; exact T.neg_ratio_slit hx₀ hσ
  exact ContDiffAt.comp (g := Complex.arg) x₀ (arg_contDiffAt hs)
    (ratioS_contDiffAt hσb hx₀).neg

lemma τS_contDiffAt {x₀ : Plane} (hx₀ : x₀ ∈ unitCircle) : ContDiffAt ℝ ∞ (T.τS σb) x₀ := by
  have hσ : σb ∈ Ioc 0 T.σmax := ⟨hσb.1, hσb.2.le⟩
  have hcz : ContDiff ℝ ∞ cz := DiskDyn.eC.symm.contDiff
  have h1 : ContDiffAt ℝ ∞ (fun z => cz (T.ptS σb z)) x₀ :=
    hcz.contDiffAt.comp x₀ (ptS_contDiffAt hσb hx₀)
  have hne : cz (T.ptS σb x₀) ≠ 0 := by rw [ptS_circle hx₀]; exact T.pt_ne_zero hx₀ hσ
  have hn : ContDiffAt ℝ ∞ (fun z => ‖cz (T.ptS σb z)‖) x₀ :=
    (contDiffAt_norm ℝ hne).comp x₀ h1
  have hnc : ContDiffAt ℝ ∞ (fun z => ((‖cz (T.ptS σb z)‖ : ℝ) : ℂ)) x₀ :=
    Complex.ofRealCLM.contDiff.contDiffAt.comp x₀ hn
  have hnne : ((‖cz (T.ptS σb x₀)‖ : ℝ) : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 hne
  have hΓ : ContDiffAt ℝ ∞ (fun z => (((T.ΓS σb z / 2 : ℝ) : ℂ) * Complex.I)) x₀ :=
    (Complex.ofRealCLM.contDiff.contDiffAt.comp x₀
      ((ΓS_contDiffAt hσb hx₀).div_const 2)).mul contDiffAt_const
  have hexp : ContDiffAt ℝ ∞ (fun z => Complex.exp (((T.ΓS σb z / 2 : ℝ) : ℂ) * Complex.I)) x₀ :=
    (Complex.contDiff_exp.contDiffAt).comp x₀ hΓ
  have e : T.τS σb = fun z => cz (T.ptS σb z) * (((‖cz (T.ptS σb z)‖ : ℝ) : ℂ))⁻¹ *
      Complex.exp (((T.ΓS σb z / 2 : ℝ) : ℂ) * Complex.I) :=
    funext fun z => by simp only [τS, div_eq_mul_inv]
  rw [e]
  exact (h1.mul (hnc.inv hnne)).mul hexp

end CollarData

end

end Rounding

end

section
-- from Scratch/RD20.lean

/-!
# Collar rounding, part 20: quantitative control of the signed radius
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal

namespace Rounding

noncomputable section

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

/-- Collar data with Taylor control. -/
structure RoundData (C : Collar D) extends CollarData C where
  mw : ℝ
  η : ℝ
  hmw : 0 < mw
  hη : 0 < η
  hη_small : η ≤ mw / 100
  wlow : ∀ x ∈ unitCircle, mw ≤ ‖wdir D x‖
  tay1 : ∀ x ∈ unitCircle, ∀ r ∈ Icc (1 - δ) 1,
    ‖C.F (r • x) - (1 - r) • ((1 / 2 : ℝ) • wdir D x)‖ ≤ η * (1 - r)
  tay2 : ∀ x ∈ unitCircle, ∀ r ∈ Icc (1 - δ) 1,
    ‖fderiv ℝ C.F (r • x) x + (1 / 2 : ℝ) • wdir D x‖ ≤ η

namespace RoundData

variable (R : RoundData C)

end RoundData

end

end Rounding

end

section
-- from Scratch/RD21.lean

/-!
# Collar rounding, part 21: complex first-order estimates for the two sheets

In complex coordinates `cz`, the normal profile of a slice is `(1 - r) · W(x)` up to a relative
error `2η`, where `W(x) = cz(wdir x / 2)`, and its slice derivative is `-W(x)` up to `2η`.
Consequences: the base-level ratio never flips to its antipode, level points of one sheet make
an acute angle, and the slice derivative makes an obtuse angle with every level point.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal ComplexConjugate

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

lemma norm_cz_le (v : Plane) : ‖cz v‖ ≤ 2 * ‖v‖ := by
  have h0 : |v 0| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 0
  have h1 : |v 1| ≤ ‖v‖ := by simpa using norm_le_pi_norm v 1
  have := Complex.norm_le_abs_re_add_abs_im (cz v)
  rw [show (cz v).re = v 0 from rfl, show (cz v).im = v 1 from rfl] at this
  linarith

lemma norm_le_norm_cz (v : Plane) : ‖v‖ ≤ ‖cz v‖ := by
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).2 fun i => ?_
  fin_cases i
  · have := Complex.abs_re_le_norm (cz v)
    rw [show (cz v).re = v 0 from rfl] at this
    simpa using this
  · have := Complex.abs_im_le_norm (cz v)
    rw [show (cz v).im = v 1 from rfl] at this
    simpa using this

lemma cz_add (a b : Plane) : cz (a + b) = cz a + cz b := map_add _ a b
lemma cz_sub (a b : Plane) : cz (a - b) = cz a - cz b := map_sub _ a b

lemma cz_smul (c : ℝ) (a : Plane) : cz (c • a) = (c : ℂ) * cz a := by
  show DiskDyn.eC.symm (c • a) = (c : ℂ) * DiskDyn.eC.symm a
  rw [map_smul, Complex.real_smul]

/-! ### Pure complex estimates -/

lemma key_pos {W ε m : ℝ} (hm : 0 < m) (hW : m ≤ W) (hε0 : 0 ≤ ε) (hε : ε ≤ m / 5) :
    0 < W ^ 2 - 2 * ε * W - ε ^ 2 := by
  nlinarith [mul_le_mul hW hW hm.le (by linarith)]

/-- Products of two approximations of `W` have positive real part. -/
lemma re_mul_conj_pos {W a b : ℂ} {α β ε m : ℝ} (hα : 0 < α) (hβ : 0 < β) (hm : 0 < m)
    (hW : m ≤ ‖W‖) (hε0 : 0 ≤ ε) (hε : ε ≤ m / 5)
    (ha : ‖a - α * W‖ ≤ α * ε) (hb : ‖b - β * W‖ ≤ β * ε) : 0 < (a * conj b).re := by
  set E₁ := a - α * W
  set E₂ := b - β * W
  have hab : a * conj b = ((α * β : ℝ) : ℂ) * (W * conj W) + (α : ℂ) * (W * conj E₂) +
      (β : ℂ) * (E₁ * conj W) + E₁ * conj E₂ := by
    have h1 : a = α * W + E₁ := by simp [E₁]
    have h2 : b = β * W + E₂ := by simp [E₂]
    rw [h1, h2]; simp only [map_add, map_mul, Complex.conj_ofReal]; push_cast; ring
  have hWW : (W * conj W).re = ‖W‖ ^ 2 := by
    rw [Complex.mul_conj, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
  have k1 : |(W * conj E₂).re| ≤ ‖W‖ * (β * ε) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_left hb (norm_nonneg _)
  have k2 : |(E₁ * conj W).re| ≤ α * ε * ‖W‖ := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]; exact mul_le_mul_of_nonneg_right ha (norm_nonneg _)
  have k3 : |(E₁ * conj E₂).re| ≤ α * ε * (β * ε) := by
    refine (Complex.abs_re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]; exact mul_le_mul ha hb (norm_nonneg _) (by positivity)
  have hre : (a * conj b).re = α * β * ‖W‖ ^ 2 + α * (W * conj E₂).re + β * (E₁ * conj W).re +
      (E₁ * conj E₂).re := by
    rw [hab, Complex.add_re, Complex.add_re, Complex.add_re, Complex.re_ofReal_mul,
      Complex.re_ofReal_mul, Complex.re_ofReal_mul, hWW]
  have hk := key_pos hm hW hε0 hε
  have hαβ : 0 < α * β := mul_pos hα hβ
  have := mul_pos hαβ hk
  rw [hre]
  have e1 := (abs_le.1 k1).1
  have e2 := (abs_le.1 k2).1
  have e3 := (abs_le.1 k3).1
  have f1 : α * (W * conj E₂).re ≥ -(α * β * (ε * ‖W‖)) := by nlinarith
  have f2 : β * (E₁ * conj W).re ≥ -(α * β * (ε * ‖W‖)) := by nlinarith
  nlinarith

/-- The slice derivative makes an obtuse angle with an approximation of `W`. -/
lemma re_mul_conj_neg {W d b : ℂ} {β ε m : ℝ} (hβ : 0 < β) (hm : 0 < m)
    (hW : m ≤ ‖W‖) (hε0 : 0 ≤ ε) (hε : ε ≤ m / 5)
    (hd : ‖d + W‖ ≤ ε) (hb : ‖b - β * W‖ ≤ β * ε) : (d * conj b).re < 0 := by
  have h := re_mul_conj_pos (W := W) (a := -d) (b := b) (α := 1) (β := β) one_pos hβ hm hW hε0 hε
    (by rw [show -d - ((1 : ℝ) : ℂ) * W = -(d + W) by push_cast; ring, norm_neg, one_mul]
        exact hd) hb
  simp only [neg_mul, Complex.neg_re] at h; linarith

/-- Cross products of approximations of two vectors do not cancel. -/
lemma cross_ne_zero {W W' a a' b b' : ℂ} {α α' β β' ε m : ℝ} (hα : 0 < α) (hα' : 0 < α')
    (hβ : 0 < β) (hβ' : 0 < β') (hm : 0 < m) (hW : m ≤ ‖W‖) (hW' : m ≤ ‖W'‖)
    (hε0 : 0 ≤ ε) (hε : ε ≤ m / 5)
    (ha : ‖a - α * W‖ ≤ α * ε) (ha' : ‖a' - α' * W'‖ ≤ α' * ε)
    (hb : ‖b - β * W‖ ≤ β * ε) (hb' : ‖b' - β' * W'‖ ≤ β' * ε) :
    a' * b + a * b' ≠ 0 := by
  intro h0
  set E₁ := a - α * W
  set E₂ := a' - α' * W'
  set E₃ := b - β * W
  set E₄ := b' - β' * W'
  have h1 : a' * b - α' * β * (W * W') = α' * (W' * E₃) + β * (E₂ * W) + E₂ * E₃ := by
    have : a' = α' * W' + E₂ := by simp [E₂]
    have h' : b = β * W + E₃ := by simp [E₃]
    rw [this, h']; ring
  have h2 : a * b' - α * β' * (W * W') = α * (W * E₄) + β' * (E₁ * W') + E₁ * E₄ := by
    have : a = α * W + E₁ := by simp [E₁]
    have h' : b' = β' * W' + E₄ := by simp [E₄]
    rw [this, h']; ring
  have n1 : ‖a' * b - α' * β * (W * W')‖ ≤ α' * β * (ε * ‖W'‖ + ε * ‖W‖ + ε ^ 2) := by
    rw [h1]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα', abs_of_pos hβ]
    have := mul_le_mul_of_nonneg_left hb (norm_nonneg W')
    have := mul_le_mul_of_nonneg_right ha' (norm_nonneg W)
    have := mul_le_mul ha' hb (norm_nonneg _) (by positivity)
    nlinarith
  have n2 : ‖a * b' - α * β' * (W * W')‖ ≤ α * β' * (ε * ‖W‖ + ε * ‖W'‖ + ε ^ 2) := by
    rw [h2]
    refine (norm_add₃_le).trans ?_
    simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hα, abs_of_pos hβ']
    have := mul_le_mul_of_nonneg_left hb' (norm_nonneg W)
    have := mul_le_mul_of_nonneg_right ha (norm_nonneg W')
    have := mul_le_mul ha hb' (norm_nonneg _) (by positivity)
    nlinarith
  have hsum : ((α' * β + α * β' : ℝ) : ℂ) * (W * W') =
      -((a' * b - α' * β * (W * W')) + (a * b' - α * β' * (W * W'))) := by
    have : a' * b + a * b' = 0 := h0
    push_cast; linear_combination this
  have hn := congrArg norm hsum
  rw [norm_neg, norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_pos (by positivity)] at hn
  have hle := (norm_add_le _ _).trans (add_le_add n1 n2)
  rw [← hn] at hle
  have hc : 0 < α' * β + α * β' := by positivity
  have hkey : ‖W‖ * ‖W'‖ ≤ ε * ‖W‖ + ε * ‖W'‖ + ε ^ 2 := by
    have : (α' * β + α * β') * (‖W‖ * ‖W'‖) ≤ (α' * β + α * β') * (ε * ‖W‖ + ε * ‖W'‖ + ε ^ 2) := by
      nlinarith
    exact le_of_mul_le_mul_left this hc
  have hp1 : 0 ≤ ‖W‖ - ε := by linarith
  have hp2 : 0 ≤ ‖W'‖ - ε := by linarith
  have : (m - ε) * (m - ε) ≤ (‖W‖ - ε) * (‖W'‖ - ε) :=
    mul_le_mul (by linarith) (by linarith) (by linarith) hp1
  nlinarith

/-! ### Application to the collar -/

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

namespace RoundData

variable (R : RoundData C)

/-- The complex half inward direction. -/
def Wc (x : Plane) : ℂ := cz ((1 / 2 : ℝ) • wdir D x)

lemma Wc_lower {x : Plane} (hx : x ∈ unitCircle) : R.mw / 2 ≤ ‖Wc (D := D) x‖ := by
  refine le_trans ?_ (norm_le_norm_cz _)
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
  have := R.wlow x hx; linarith

lemma czF_approx {x : Plane} (hx : x ∈ unitCircle) {r : ℝ} (hr : r ∈ Icc (1 - R.δ) 1) :
    ‖cz (C.F (r • x)) - ((1 - r : ℝ) : ℂ) * Wc (D := D) x‖ ≤ (1 - r) * (2 * R.η) := by
  have h := R.tay1 x hx r hr
  have e : cz (C.F (r • x)) - ((1 - r : ℝ) : ℂ) * Wc (D := D) x =
      cz (C.F (r • x) - (1 - r) • ((1 / 2 : ℝ) • wdir D x)) := by
    rw [cz_sub, cz_smul, Wc]
  rw [e]
  calc _ ≤ 2 * ‖C.F (r • x) - (1 - r) • ((1 / 2 : ℝ) • wdir D x)‖ := norm_cz_le _
    _ ≤ 2 * (R.η * (1 - r)) := by gcongr
    _ = _ := by ring

lemma czdF_approx {x : Plane} (hx : x ∈ unitCircle) {r : ℝ} (hr : r ∈ Icc (1 - R.δ) 1) :
    ‖cz (fderiv ℝ C.F (r • x) x) + Wc (D := D) x‖ ≤ 2 * R.η := by
  have h := R.tay2 x hx r hr
  have e : cz (fderiv ℝ C.F (r • x) x) + Wc (D := D) x =
      cz (fderiv ℝ C.F (r • x) x + (1 / 2 : ℝ) • wdir D x) := by rw [cz_add, Wc]
  rw [e]
  calc _ ≤ 2 * ‖fderiv ℝ C.F (r • x) x + (1 / 2 : ℝ) • wdir D x‖ := norm_cz_le _
    _ ≤ 2 * R.η := by gcongr

lemma eps_small : 2 * R.η ≤ R.mw / 2 / 5 := by have := R.hη_small; have := R.hmw; linarith

lemma eps_nonneg : 0 ≤ 2 * R.η := by have := R.hη; linarith

/-- The level point in complex form. -/
lemma czpt_approx {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Icc 0 R.σmax) :
    ‖cz (R.pt x σ) - ((1 - R.lev x σ : ℝ) : ℂ) * Wc (D := D) x‖ ≤
      (1 - R.lev x σ) * (2 * R.η) :=
  R.czF_approx hx (R.lev_spec hx hσ).1

lemma one_sub_lev_pos {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 R.σmax) :
    0 < 1 - R.lev x σ := by have := R.lev_lt_one hx hσ; linarith

/-- **The base ratio never flips to its antipode.** -/
theorem ratio_ne_neg {x : Plane} (hx : x ∈ unitCircle) {σ σ' : ℝ} (hσ : σ ∈ Ioc 0 R.σmax)
    (hσ' : σ' ∈ Ioc 0 R.σmax) : R.ratio x σ ≠ -R.ratio x σ' := by
  have hx' := neg_unitCircle hx
  intro h
  have ha0 := R.pt_ne_zero hx hσ
  have hb0 := R.pt_ne_zero hx hσ'
  have hcross : cz (R.pt (-x) σ) * cz (R.pt x σ') + cz (R.pt x σ) * cz (R.pt (-x) σ') = 0 := by
    simp only [CollarData.ratio] at h
    field_simp at h
    linear_combination h
  have hm : 0 < R.mw / 2 := by have := R.hmw; positivity
  exact cross_ne_zero (R.one_sub_lev_pos hx hσ) (R.one_sub_lev_pos hx' hσ)
    (R.one_sub_lev_pos hx hσ') (R.one_sub_lev_pos hx' hσ') hm (R.Wc_lower hx) (R.Wc_lower hx')
    R.eps_nonneg R.eps_small
    (R.czpt_approx hx (Ioc_subset_Icc_self hσ))
    (R.czpt_approx hx' (Ioc_subset_Icc_self hσ))
    (R.czpt_approx hx (Ioc_subset_Icc_self hσ'))
    (R.czpt_approx hx' (Ioc_subset_Icc_self hσ'))
    hcross

end RoundData

end

end Rounding

end

section
-- from Scratch/RD22.lean

/-!
# Collar rounding, part 22: the rotation angle varies by less than `π` across levels

`Γ σ x` is continuous in the level `σ` (interior levels) and never differs from the base angle
by `±π` (that would flip the ratio to its antipode, excluded in RD21). By the intermediate
value theorem `|Γ σ x - Γ σ_b x| < π` for all interior levels, and hence the two partially
rotated sheets stay disjoint: `ratio x σ ≠ exp(i b Γ_b)` for every `b ∈ [0, 1]`.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

namespace CollarData

variable (T : CollarData C)

lemma pt_continuousAt {x : Plane} (hx : x ∈ unitCircle) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo 0 T.σmax) :
    ContinuousAt (fun σ => T.pt x σ) σ₀ := by
  have hr := T.lev_mem_Ioo hσ₀ hx
  have hrI : T.lev x σ₀ ∈ Icc (1 - T.δ) 1 := ⟨hr.1.le, hr.2.le⟩
  obtain ⟨hz, ht⟩ := T.tube x hx _ hrI
  obtain ⟨hd, -⟩ := collar_point C hx (by linarith [T.hδ1, hr.1]) hr.2.le hz ht
  have hF := (C.F_contDiffAt_int hz hd ht).continuousAt
  have hl : ContinuousAt (fun σ => T.lev x σ • x) σ₀ :=
    (T.lev_continuousAt hx hσ₀).smul continuousAt_const
  exact ContinuousAt.comp (g := C.F) hF hl

lemma ratio_continuousAt {x : Plane} (hx : x ∈ unitCircle) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo 0 T.σmax) :
    ContinuousAt (fun σ => T.ratio x σ) σ₀ := by
  have hcz : Continuous cz := DiskDyn.eC.symm.continuous
  have h1 := hcz.continuousAt.comp (T.pt_continuousAt hx hσ₀)
  have h2 := hcz.continuousAt.comp (T.pt_continuousAt (neg_unitCircle hx) hσ₀)
  have hne : cz (T.pt x σ₀) ≠ 0 := T.pt_ne_zero hx ⟨hσ₀.1, hσ₀.2.le⟩
  exact h2.div h1 hne

lemma Γ_continuousAt {x : Plane} (hx : x ∈ unitCircle) {σ₀ : ℝ} (hσ₀ : σ₀ ∈ Ioo 0 T.σmax) :
    ContinuousAt (fun σ => T.Γ σ x) σ₀ := by
  have hs := T.neg_ratio_slit hx ⟨hσ₀.1, hσ₀.2.le⟩
  exact ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg hs)
    (T.ratio_continuousAt hx hσ₀).neg

/-- `-ratio = exp(iΓ)`. -/
lemma neg_ratio_eq {x : Plane} (hx : x ∈ unitCircle) {σ : ℝ} (hσ : σ ∈ Ioc 0 T.σmax) :
    -T.ratio x σ = Complex.exp ((T.Γ σ x : ℂ) * Complex.I) := by
  have := Complex.norm_mul_exp_arg_mul_I (-T.ratio x σ)
  rw [norm_neg, T.abs_ratio hx hσ, Complex.ofReal_one, one_mul] at this
  rw [Γ, this]

end CollarData

namespace RoundData

variable (R : RoundData C)

/-- **The rotation angle stays within `π` of its base value.** -/
theorem Γ_close {x : Plane} (hx : x ∈ unitCircle) {σ σb : ℝ} (hσ : σ ∈ Ioo 0 R.σmax)
    (hσb : σb ∈ Ioo 0 R.σmax) : |R.Γ σ x - R.Γ σb x| < π := by
  have hcont : ContinuousOn (fun t => R.Γ t x) (uIcc σb σ) := by
    intro t ht
    have ht' : t ∈ Ioo 0 R.σmax := by
      rcases le_total σb σ with h | h
      · rw [uIcc_of_le h] at ht; exact ⟨lt_of_lt_of_le hσb.1 ht.1, lt_of_le_of_lt ht.2 hσ.2⟩
      · rw [uIcc_of_ge h] at ht; exact ⟨lt_of_lt_of_le hσ.1 ht.1, lt_of_le_of_lt ht.2 hσb.2⟩
    exact (R.Γ_continuousAt hx ht').continuousWithinAt
  have hIoo : ∀ t ∈ uIcc σb σ, t ∈ Ioc 0 R.σmax := by
    intro t ht
    rcases le_total σb σ with h | h
    · rw [uIcc_of_le h] at ht; exact ⟨lt_of_lt_of_le hσb.1 ht.1, (lt_of_le_of_lt ht.2 hσ.2).le⟩
    · rw [uIcc_of_ge h] at ht; exact ⟨lt_of_lt_of_le hσ.1 ht.1, (lt_of_le_of_lt ht.2 hσb.2).le⟩
  have hb : σb ∈ Ioc 0 R.σmax := ⟨hσb.1, hσb.2.le⟩
  -- a level where the angle differs by exactly `±π` is impossible
  have hno : ∀ t ∈ uIcc σb σ, ∀ s : ℝ, (s = π ∨ s = -π) → R.Γ t x ≠ R.Γ σb x + s := by
    intro t ht s hs he
    have h1 := R.neg_ratio_eq hx (hIoo t ht)
    have h2 := R.neg_ratio_eq hx hb
    rw [he] at h1
    have hflip : R.ratio x t = -R.ratio x σb := by
      have hs' : Complex.exp ((s : ℂ) * Complex.I) = -1 := by
        rcases hs with rfl | rfl
        · exact Complex.exp_pi_mul_I
        · rw [Complex.ofReal_neg, neg_mul, Complex.exp_neg, Complex.exp_pi_mul_I]; norm_num
      have : Complex.exp (((R.Γ σb x + s : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((R.Γ σb x : ℂ) * Complex.I) * Complex.exp ((s : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]; congr 1; push_cast; ring
      rw [this, hs', ← h2] at h1
      linear_combination -h1
    exact R.ratio_ne_neg hx (hIoo t ht) hb hflip
  have hσσ : σ ∈ uIcc σb σ := right_mem_uIcc
  have hbb : σb ∈ uIcc σb σ := left_mem_uIcc
  have hΓσ := R.abs_Γ_lt hx (hIoo σ hσσ)
  have hΓb := R.abs_Γ_lt hx hb
  rw [abs_lt] at hΓσ hΓb ⊢
  by_contra hc
  rw [not_and_or, not_lt, not_lt] at hc
  rcases hc with hc | hc
  · -- `Γ σ ≤ Γ σb - π`
    have hmem : R.Γ σb x - π ∈ uIcc (R.Γ σb x) (R.Γ σ x) := by
      rw [uIcc_of_ge (by linarith)]; exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc hcont hmem
    exact hno t ht (-π) (Or.inr rfl) (by simp only at hte; rw [hte]; ring)
  · -- `Γ σ ≥ Γ σb + π`
    have hmem : R.Γ σb x + π ∈ uIcc (R.Γ σb x) (R.Γ σ x) := by
      rw [uIcc_of_le (by linarith)]; exact ⟨by linarith, by linarith⟩
    obtain ⟨t, ht, hte⟩ := intermediate_value_uIcc hcont hmem
    exact hno t ht π (Or.inl rfl) (by simp only at hte; rw [hte])

lemma neg_one_lt_cos {θ : ℝ} (h : |θ| < π) : -1 < Real.cos θ := by
  rw [← Real.cos_abs, ← Real.cos_pi]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg θ) le_rfl h

/-- **Partially rotated sheets stay disjoint.** -/
theorem ratio_ne_rot {x : Plane} (hx : x ∈ unitCircle) {σ σb : ℝ} (hσ : σ ∈ Ioo 0 R.σmax)
    (hσb : σb ∈ Ioo 0 R.σmax) {b : ℝ} (hb : b ∈ Icc (0 : ℝ) 1) :
    R.ratio x σ ≠ Complex.exp (((b * R.Γ σb x : ℝ) : ℂ) * Complex.I) := by
  intro he
  have hσ' : σ ∈ Ioc 0 R.σmax := ⟨hσ.1, hσ.2.le⟩
  have hclose := R.Γ_close hx hσ hσb
  have hΓσ := R.abs_Γ_lt hx hσ'
  set G := R.Γ σ x
  set Gb := R.Γ σb x
  have hθ : |G - b * Gb| < π := by
    rw [abs_lt] at hclose hΓσ ⊢
    rcases le_total 0 Gb with h | h
    · have h1 : b * Gb ≤ Gb := by nlinarith [hb.2]
      have h2 : 0 ≤ b * Gb := mul_nonneg hb.1 h
      constructor <;> linarith
    · have h1 : Gb ≤ b * Gb := by nlinarith [hb.2]
      have h2 : b * Gb ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hb.1 h
      constructor <;> linarith
  have h1 := R.neg_ratio_eq hx hσ'
  rw [he] at h1
  have hexp : Complex.exp (((G - b * Gb : ℝ) : ℂ) * Complex.I) = -1 := by
    have : Complex.exp (((G - b * Gb : ℝ) : ℂ) * Complex.I) =
        Complex.exp ((G : ℂ) * Complex.I) * Complex.exp (-(((b * Gb : ℝ) : ℂ) * Complex.I)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [this, ← h1, Complex.exp_neg]
    have hne : Complex.exp (((b * Gb : ℝ) : ℂ) * Complex.I) ≠ 0 := Complex.exp_ne_zero _
    field_simp
  have hre := congrArg Complex.re hexp
  rw [Complex.exp_ofReal_mul_I_re] at hre
  have := neg_one_lt_cos hθ
  simp at hre
  linarith

end RoundData

end

end Rounding

end

section
-- from Scratch/RD23.lean

/-!
# Collar rounding, part 23: the normal map

In every normal plane (slice `x`) we replace the normal vector `n` (complex `ζ = cz n`,
level `σ = |n|²`) by
* `M = exp(i β(σ) Γ_b(x)/2) ζ` (rotation by a level-dependent fraction of `Γ_b/2`), and then
* `n' = M - χ(σ) (M - Re(M τ̄) τ)` (projection onto the target line `ℝ τ(x)` near the knot),
where `β = 1` below `σ₁`, `β = 0` above `σ₂`, `χ = 1` below `σ_b/2`, `χ = 0` above `σ_b`.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

/-- Smooth cutoff: `1` for `σ ≤ a`, `0` for `σ ≥ b`. -/
def cut (a b σ : ℝ) : ℝ := Real.smoothTransition ((b - σ) / (b - a))

lemma cut_one {a b σ : ℝ} (hab : a < b) (h : σ ≤ a) : cut a b σ = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by linarith)]; linarith

lemma cut_zero {a b σ : ℝ} (hab : a < b) (h : b ≤ σ) : cut a b σ = 0 := by
  apply Real.smoothTransition.zero_of_nonpos
  exact div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)

lemma cut_nonneg (a b σ : ℝ) : 0 ≤ cut a b σ := Real.smoothTransition.nonneg _
lemma cut_le_one (a b σ : ℝ) : cut a b σ ≤ 1 := Real.smoothTransition.le_one _

lemma cut_contDiff (a b : ℝ) : ContDiff ℝ ∞ (cut a b) := by
  unfold cut
  exact (Real.smoothTransition.contDiff (n := ⊤)).comp
    ((contDiff_const.sub contDiff_id).div_const _)

/-- The level thresholds. -/
structure Zones where
  σr : ℝ
  σb : ℝ
  σ₁ : ℝ
  σ₂ : ℝ
  h0 : 0 < σb
  h1 : σb < σ₁
  h2 : σ₁ < σ₂

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

namespace CollarData

variable (T : CollarData C) (Z : Zones)

/-- The rotation step. -/
def rotM (x n : Plane) : ℂ :=
  Complex.exp (((cut Z.σ₁ Z.σ₂ (planeNormSq n) * T.ΓS Z.σr x / 2 : ℝ) : ℂ) * Complex.I) * cz n

/-- The normal map in complex form. -/
def nmapC (x n : Plane) : ℂ :=
  T.rotM Z x n - (cut (Z.σb / 2) Z.σb (planeNormSq n) : ℂ) *
    (T.rotM Z x n - ((T.rotM Z x n * conj (T.τS Z.σr x)).re : ℂ) * T.τS Z.σr x)

/-- The normal map. -/
def nmap (x n : Plane) : Plane := DiskDyn.eC (T.nmapC Z x n)

variable {T Z}

lemma cz_nmap (x n : Plane) : cz (T.nmap Z x n) = T.nmapC Z x n := by
  simp [nmap, cz]

lemma planeNormSq_nmap (x n : Plane) : planeNormSq (T.nmap Z x n) = ‖T.nmapC Z x n‖ ^ 2 :=
  DiskDyn.planeNormSq_eC _

lemma norm_cz_sq (n : Plane) : ‖cz n‖ ^ 2 = planeNormSq n := by
  rw [← Complex.normSq_eq_norm_sq, cz_normSq]

lemma norm_rotM (x n : Plane) : ‖T.rotM Z x n‖ = ‖cz n‖ := by
  rw [rotM, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]

/-- Far from the knot the normal map is the identity. -/
lemma nmap_of_ge {x n : Plane} (h : Z.σ₂ ≤ planeNormSq n) : T.nmap Z x n = n := by
  have h1 : cut Z.σ₁ Z.σ₂ (planeNormSq n) = 0 := cut_zero Z.h2 h
  have h2 : cut (Z.σb / 2) Z.σb (planeNormSq n) = 0 :=
    cut_zero (by linarith [Z.h0]) (by linarith [Z.h1, Z.h2])
  have : T.nmapC Z x n = cz n := by
    simp only [nmapC, rotM, h1, h2, zero_mul, zero_div, Complex.ofReal_zero, zero_mul,
      Complex.exp_zero, one_mul, sub_zero]
  rw [nmap, this]; simp [cz]

/-- Above the base level the normal map is a rotation. -/
lemma nmapC_of_ge_b {x n : Plane} (h : Z.σb ≤ planeNormSq n) : T.nmapC Z x n = T.rotM Z x n := by
  have h2 : cut (Z.σb / 2) Z.σb (planeNormSq n) = 0 := cut_zero (by linarith [Z.h0]) h
  simp only [nmapC, h2, Complex.ofReal_zero, zero_mul, sub_zero]

lemma planeNormSq_nmap_of_ge_b {x n : Plane} (h : Z.σb ≤ planeNormSq n) :
    planeNormSq (T.nmap Z x n) = planeNormSq n := by
  rw [planeNormSq_nmap, nmapC_of_ge_b h, norm_rotM, norm_cz_sq]

/-- Below `σ₁` the rotation is the full half-angle. -/
lemma rotM_of_le {x n : Plane} (h : planeNormSq n ≤ Z.σ₁) :
    T.rotM Z x n = Complex.exp (((T.ΓS Z.σr x / 2 : ℝ) : ℂ) * Complex.I) * cz n := by
  have h1 : cut Z.σ₁ Z.σ₂ (planeNormSq n) = 1 := cut_one Z.h2 h
  simp only [rotM, h1, one_mul]

/-- The component along the target direction is that of the rotation step. -/
lemma re_nmapC {x n : Plane} (hτ : ‖T.τS Z.σr x‖ = 1) :
    (T.nmapC Z x n * conj (T.τS Z.σr x)).re = (T.rotM Z x n * conj (T.τS Z.σr x)).re := by
  set τ := T.τS Z.σr x
  set M := T.rotM Z x n
  set c := cut (Z.σb / 2) Z.σb (planeNormSq n)
  have hττ : τ * conj τ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hτ]; simp
  have : T.nmapC Z x n * conj τ = (1 - c) * (M * conj τ) + c * (((M * conj τ).re : ℂ) * (τ * conj τ)) := by
    simp only [nmapC]; ring
  rw [this, hττ, mul_one]
  simp only [Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re, Complex.ofReal_re,
    Complex.sub_im, Complex.one_im, Complex.ofReal_im, zero_mul, sub_zero, mul_zero]
  ring

/-- The normal map does not increase the level. -/
lemma norm_nmapC_le {x n : Plane} (hτ : ‖T.τS Z.σr x‖ = 1) :
    ‖T.nmapC Z x n‖ ^ 2 ≤ planeNormSq n := by
  set τ := T.τS Z.σr x
  set M := T.rotM Z x n
  set c := cut (Z.σb / 2) Z.σb (planeNormSq n)
  have hc0 := cut_nonneg (Z.σb / 2) Z.σb (planeNormSq n)
  have hc1 := cut_le_one (Z.σb / 2) Z.σb (planeNormSq n)
  have hττ : τ * conj τ = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hτ]; simp
  -- write `M τ̄ = p + i q`
  set p := (M * conj τ).re
  set q := (M * conj τ).im
  have hM : M = ((p : ℂ) + (q : ℂ) * Complex.I) * τ := by
    have : M = (M * conj τ) * τ := by
      rw [mul_assoc, mul_comm (conj τ), hττ, mul_one]
    rw [this]; congr 1; exact (Complex.re_add_im _).symm
  have hn : T.nmapC Z x n = ((p : ℂ) + ((1 - c) * q : ℝ) * Complex.I) * τ := by
    have e : T.nmapC Z x n = M - (c : ℂ) * (M - (p : ℂ) * τ) := rfl
    rw [e, hM]
    push_cast; ring
  have hMn : ‖M‖ ^ 2 = p ^ 2 + q ^ 2 := by
    rw [hM, norm_mul, hτ, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  have hnn : ‖T.nmapC Z x n‖ ^ 2 = p ^ 2 + ((1 - c) * q) ^ 2 := by
    rw [hn, norm_mul, hτ, mul_one, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp; ring
  have hMz : ‖M‖ ^ 2 = planeNormSq n := by rw [norm_rotM, norm_cz_sq]
  rw [hnn, ← hMz, hMn]
  have : ((1 - c) * q) ^ 2 ≤ q ^ 2 := by
    rw [mul_pow]
    have : (1 - c) ^ 2 ≤ 1 := by nlinarith
    nlinarith [sq_nonneg q]
  linarith

lemma nmapC_zero (x : Plane) : T.nmapC Z x 0 = 0 := by
  have : cz 0 = 0 := map_zero _
  simp [nmapC, rotM, this]

lemma nmap_zero (x : Plane) : T.nmap Z x 0 = 0 := by
  rw [nmap, nmapC_zero]; simp

/-- **Joint smoothness of the normal map near the circle.** -/
lemma nmap_contDiffAt (hσr : Z.σr ∈ Ioo 0 T.σmax) {x₀ n₀ : Plane} (hx₀ : x₀ ∈ unitCircle) :
    ContDiffAt ℝ ∞ (fun p : Plane × Plane => T.nmap Z p.1 p.2) (x₀, n₀) := by
  have hcz : ContDiff ℝ ∞ cz := DiskDyn.eC.symm.contDiff
  have hΓ : ContDiffAt ℝ ∞ (fun p : Plane × Plane => T.ΓS Z.σr p.1) (x₀, n₀) :=
    ContDiffAt.comp (g := T.ΓS Z.σr) (x₀, n₀) (T.ΓS_contDiffAt hσr hx₀) contDiffAt_fst
  have hτ : ContDiffAt ℝ ∞ (fun p : Plane × Plane => T.τS Z.σr p.1) (x₀, n₀) :=
    ContDiffAt.comp (g := T.τS Z.σr) (x₀, n₀) (T.τS_contDiffAt hσr hx₀) contDiffAt_fst
  have hσ : ContDiffAt ℝ ∞ (fun p : Plane × Plane => planeNormSq p.2) (x₀, n₀) :=
    planeNormSq_contDiff.contDiffAt.comp _ contDiffAt_snd
  have hβ : ContDiffAt ℝ ∞ (fun p : Plane × Plane => cut Z.σ₁ Z.σ₂ (planeNormSq p.2)) (x₀, n₀) :=
    (cut_contDiff _ _).contDiffAt.comp _ hσ
  have hχ : ContDiffAt ℝ ∞ (fun p : Plane × Plane => cut (Z.σb / 2) Z.σb (planeNormSq p.2))
      (x₀, n₀) := (cut_contDiff _ _).contDiffAt.comp _ hσ
  have hofR : ContDiff ℝ ∞ (fun t : ℝ => (t : ℂ)) := Complex.ofRealCLM.contDiff
  have hang : ContDiffAt ℝ ∞ (fun p : Plane × Plane =>
      (((cut Z.σ₁ Z.σ₂ (planeNormSq p.2) * T.ΓS Z.σr p.1 / 2 : ℝ) : ℂ) * Complex.I)) (x₀, n₀) :=
    (hofR.contDiffAt.comp _ ((hβ.mul hΓ).div_const 2)).mul contDiffAt_const
  have hM : ContDiffAt ℝ ∞ (fun p : Plane × Plane => T.rotM Z p.1 p.2) (x₀, n₀) :=
    (Complex.contDiff_exp.contDiffAt.comp _ hang).mul (hcz.contDiffAt.comp _ contDiffAt_snd)
  have hconj : ContDiffAt ℝ ∞ (fun p : Plane × Plane => conj (T.τS Z.σr p.1)) (x₀, n₀) :=
    Complex.conjCLE.contDiff.contDiffAt.comp _ hτ
  have hre : ContDiffAt ℝ ∞ (fun p : Plane × Plane =>
      (((T.rotM Z p.1 p.2 * conj (T.τS Z.σr p.1)).re : ℝ) : ℂ)) (x₀, n₀) :=
    hofR.contDiffAt.comp _ (Complex.reCLM.contDiff.contDiffAt.comp _ (hM.mul hconj))
  have hN : ContDiffAt ℝ ∞ (fun p : Plane × Plane => T.nmapC Z p.1 p.2) (x₀, n₀) :=
    hM.sub ((hofR.contDiffAt.comp _ hχ).mul (hM.sub (hre.mul hτ)))
  exact DiskDyn.eC.contDiff.contDiffAt.comp _ hN

end CollarData

end

end Rounding

end

section
-- from Scratch/RD24.lean

/-!
# Collar rounding, part 24: the normal map along slices

Along a slice `r ↦ F(r x)`:
* the component of the rounded normal along the target direction `τ(x)` is
  `Re(cz(F(r x)) · conj(cb x)) / |cb x|` wherever the full rotation applies; this slice function
  is positive for `r < 1`, vanishes at `r = 1`, and is strictly decreasing;
* the rounded slice is injective (`slice_inj`);
* the rounded slices of `x` and `-x` only meet at the knot (`slice_disj`).
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

lemma exp_mul_conj_exp (θ : ℝ) :
    Complex.exp ((θ : ℂ) * Complex.I) * conj (Complex.exp ((θ : ℂ) * Complex.I)) = 1 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I]; simp

namespace RoundData

variable (R : RoundData C)

/-- The base point of a slice. -/
def cb (σb : ℝ) (x : Plane) : ℂ := cz (R.pt x σb)

/-- The slice function along the target direction. -/
def hs (σb : ℝ) (x : Plane) (r : ℝ) : ℝ := (cz (C.F (r • x)) * conj (R.cb σb x)).re

lemma F_slice_hasDerivAt {x : Plane} (hx : x ∈ unitCircle) {r : ℝ} (hr : r ∈ Icc (1 - R.δ) 1) :
    HasDerivAt (fun r : ℝ => C.F (r • x)) (fderiv ℝ C.F (r • x) x) r := by
  have hF := ((R.C1 x hx r hr).differentiableAt (by simp)).hasFDerivAt
  have hline : HasDerivAt (fun r : ℝ => r • x) x r := by simpa using (hasDerivAt_id r).smul_const x
  have h1 := hF.comp_hasDerivAt r hline
  exact h1

lemma hs_hasDerivAt (σb : ℝ) {x : Plane} (hx : x ∈ unitCircle) {r : ℝ}
    (hr : r ∈ Icc (1 - R.δ) 1) :
    HasDerivAt (R.hs σb x) ((cz (fderiv ℝ C.F (r • x) x) * conj (R.cb σb x)).re) r := by
  have h1 : HasDerivAt (fun r : ℝ => cz (C.F (r • x))) (cz (fderiv ℝ C.F (r • x) x)) r :=
    DiskDyn.eC.symm.hasFDerivAt.comp_hasDerivAt r (R.F_slice_hasDerivAt hx hr)
  have h2 := h1.mul_const (conj (R.cb σb x))
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt r h2

lemma cb_approx {x : Plane} (hx : x ∈ unitCircle) {σb : ℝ} (hσb : σb ∈ Ioc 0 R.σmax) :
    ‖R.cb σb x - ((1 - R.lev x σb : ℝ) : ℂ) * Wc (D := D) x‖ ≤ (1 - R.lev x σb) * (2 * R.η) :=
  R.czpt_approx hx (Ioc_subset_Icc_self hσb)

lemma cb_ne {x : Plane} (hx : x ∈ unitCircle) {σb : ℝ} (hσb : σb ∈ Ioc 0 R.σmax) :
    R.cb σb x ≠ 0 := R.pt_ne_zero hx hσb

lemma hs_pos {x : Plane} (hx : x ∈ unitCircle) {σb : ℝ} (hσb : σb ∈ Ioc 0 R.σmax) {r : ℝ}
    (hr : r ∈ Ico (1 - R.δ) 1) : 0 < R.hs σb x r := by
  have hm : 0 < R.mw / 2 := by have := R.hmw; positivity
  exact re_mul_conj_pos (by linarith [hr.2]) (R.one_sub_lev_pos hx hσb) hm (R.Wc_lower hx)
    R.eps_nonneg R.eps_small (R.czF_approx hx ⟨hr.1, hr.2.le⟩) (R.cb_approx hx hσb)

lemma hs_one {x : Plane} (hx : x ∈ unitCircle) (σb : ℝ) : R.hs σb x 1 = 0 := by
  have : cz (C.F x) = 0 := by rw [C.F_circle hx]; exact map_zero _
  simp [hs, this]

lemma hs_nonneg {x : Plane} (hx : x ∈ unitCircle) {σb : ℝ} (hσb : σb ∈ Ioc 0 R.σmax) {r : ℝ}
    (hr : r ∈ Icc (1 - R.δ) 1) : 0 ≤ R.hs σb x r := by
  rcases eq_or_lt_of_le hr.2 with h | h
  · rw [h, R.hs_one hx]
  · exact (R.hs_pos hx hσb ⟨hr.1, h⟩).le

lemma hs_eq_zero {x : Plane} (hx : x ∈ unitCircle) {σb : ℝ} (hσb : σb ∈ Ioc 0 R.σmax) {r : ℝ}
    (hr : r ∈ Icc (1 - R.δ) 1) (h0 : R.hs σb x r = 0) : r = 1 := by
  by_contra hne
  have := R.hs_pos hx hσb ⟨hr.1, lt_of_le_of_ne hr.2 hne⟩
  linarith

lemma hs_strictAnti {x : Plane} (hx : x ∈ unitCircle) {σb : ℝ} (hσb : σb ∈ Ioc 0 R.σmax) :
    StrictAntiOn (R.hs σb x) (Icc (1 - R.δ) 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc _ _)
    (fun r hr => (R.hs_hasDerivAt σb hx hr).continuousAt.continuousWithinAt) ?_
  intro r hr
  rw [interior_Icc] at hr
  rw [(R.hs_hasDerivAt σb hx (Ioo_subset_Icc_self hr)).deriv]
  have hm : 0 < R.mw / 2 := by have := R.hmw; positivity
  exact re_mul_conj_neg (R.one_sub_lev_pos hx hσb) hm (R.Wc_lower hx) R.eps_nonneg R.eps_small
    (R.czdF_approx hx (Ioo_subset_Icc_self hr)) (R.cb_approx hx hσb)

/-! ### The target direction and the rotation angle on the circle -/

lemma τS_eq {x : Plane} (hx : x ∈ unitCircle) (σb : ℝ) :
    R.τS σb x = R.cb σb x / (‖R.cb σb x‖ : ℂ) *
      Complex.exp (((R.Γ σb x / 2 : ℝ) : ℂ) * Complex.I) := by
  rw [CollarData.τS_circle hx]; rfl

lemma norm_τS {x : Plane} (hx : x ∈ unitCircle) {σb : ℝ} (hσb : σb ∈ Ioc 0 R.σmax) :
    ‖R.τS σb x‖ = 1 := by
  rw [CollarData.τS_circle hx]; exact R.norm_τc hx hσb

lemma τS_neg {x : Plane} (hx : x ∈ unitCircle) {σb : ℝ} (hσb : σb ∈ Ioc 0 R.σmax) :
    R.τS σb (-x) = -R.τS σb x := by
  rw [CollarData.τS_circle hx, CollarData.τS_circle (neg_unitCircle hx)]; exact R.τc_neg hx hσb

lemma ΓS_neg {x : Plane} (hx : x ∈ unitCircle) {σb : ℝ} (hσb : σb ∈ Ioc 0 R.σmax) :
    R.ΓS σb (-x) = -R.ΓS σb x := by
  rw [CollarData.ΓS_circle hx, CollarData.ΓS_circle (neg_unitCircle hx)]; exact R.Γ_neg hx hσb

/-! ### The rounded slice -/

variable {Z : Zones}

/-- The component along `τ` of the rounded normal, where the full rotation applies. -/
lemma re_nmap_slice {x : Plane} (hx : x ∈ unitCircle) (hσr : Z.σr ∈ Ioo 0 R.σmax) {r : ℝ}
    (hle : planeNormSq (C.F (r • x)) ≤ Z.σ₁) :
    (R.nmapC Z x (C.F (r • x)) * conj (R.τS Z.σr x)).re = R.hs Z.σr x r / ‖R.cb Z.σr x‖ := by
  have hσr' : Z.σr ∈ Ioc 0 R.σmax := ⟨hσr.1, hσr.2.le⟩
  rw [CollarData.re_nmapC (R.norm_τS hx hσr'), CollarData.rotM_of_le hle, R.τS_eq hx,
    CollarData.ΓS_circle hx]
  set θ := R.Γ Z.σr x / 2
  set c := R.cb Z.σr x
  set ζ := cz (C.F (r • x))
  have hc : (‖c‖ : ℂ) ≠ 0 := by exact_mod_cast norm_ne_zero_iff.2 (R.cb_ne hx hσr')
  have e : Complex.exp ((θ : ℂ) * Complex.I) * ζ *
      conj (c / (‖c‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) =
      (ζ * conj c) / (‖c‖ : ℂ) *
        (Complex.exp ((θ : ℂ) * Complex.I) * conj (Complex.exp ((θ : ℂ) * Complex.I))) := by
    simp only [map_mul, map_div₀, Complex.conj_ofReal]; ring
  rw [e, exp_mul_conj_exp, mul_one, Complex.div_ofReal_re]
  rfl

/-- **Rounded slices are injective.** -/
theorem slice_inj {x : Plane} (hx : x ∈ unitCircle) (hσr : Z.σr ∈ Ioo 0 R.σmax) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Icc (1 - R.δ) 1) (hr₂ : r₂ ∈ Icc (1 - R.δ) 1)
    (he : R.nmap Z x (C.F (r₁ • x)) = R.nmap Z x (C.F (r₂ • x))) : r₁ = r₂ := by
  have hσr' : Z.σr ∈ Ioc 0 R.σmax := ⟨hσr.1, hσr.2.le⟩
  have hτ := R.norm_τS hx hσr'
  have hC : R.nmapC Z x (C.F (r₁ • x)) = R.nmapC Z x (C.F (r₂ • x)) := by
    rw [← CollarData.cz_nmap, ← CollarData.cz_nmap, he]
  have hN : planeNormSq (R.nmap Z x (C.F (r₁ • x))) = planeNormSq (R.nmap Z x (C.F (r₂ • x))) := by
    rw [he]
  set σ₁ := planeNormSq (C.F (r₁ • x))
  set σ₂ := planeNormSq (C.F (r₂ • x))
  have hg1 : gsl (C := C) x r₁ = σ₁ := rfl
  have hg2 : gsl (C := C) x r₂ = σ₂ := rfl
  have hinj := (R.gsl_strictAnti hx).injOn
  rcases le_or_gt σ₁ Z.σb with h1 | h1 <;> rcases le_or_gt σ₂ Z.σb with h2 | h2
  · -- both in the projection zone
    have e1 := R.re_nmap_slice hx hσr (r := r₁) (h1.trans Z.h1.le)
    have e2 := R.re_nmap_slice hx hσr (r := r₂) (h2.trans Z.h1.le)
    rw [hC] at e1
    rw [e1] at e2
    have hc : ‖R.cb Z.σr x‖ ≠ 0 := norm_ne_zero_iff.2 (R.cb_ne hx hσr')
    have : R.hs Z.σr x r₂ = R.hs Z.σr x r₁ := by
      field_simp at e2; linarith
    exact ((R.hs_strictAnti hx hσr').injOn hr₂ hr₁ this).symm
  · exfalso
    have k1 : planeNormSq (R.nmap Z x (C.F (r₁ • x))) ≤ σ₁ := by
      rw [CollarData.planeNormSq_nmap]; exact CollarData.norm_nmapC_le hτ
    rw [hN, CollarData.planeNormSq_nmap_of_ge_b h2.le] at k1
    linarith
  · exfalso
    have k2 : planeNormSq (R.nmap Z x (C.F (r₂ • x))) ≤ σ₂ := by
      rw [CollarData.planeNormSq_nmap]; exact CollarData.norm_nmapC_le hτ
    rw [← hN, CollarData.planeNormSq_nmap_of_ge_b h1.le] at k2
    linarith
  · rw [CollarData.planeNormSq_nmap_of_ge_b h1.le, CollarData.planeNormSq_nmap_of_ge_b h2.le] at hN
    exact hinj hr₁ hr₂ (hg1.trans (hN.trans hg2.symm))

/-- **Rounded slices of antipodal slice points only meet at the knot.** -/
theorem slice_disj {x : Plane} (hx : x ∈ unitCircle) (hσr : Z.σr ∈ Ioo 0 R.σmax)
    (hZ : Z.σ₂ < R.σmax) {r₁ r₂ : ℝ}
    (hr₁ : r₁ ∈ Icc (1 - R.δ) 1) (hr₂ : r₂ ∈ Icc (1 - R.δ) 1)
    (he : R.nmap Z x (C.F (r₁ • x)) = R.nmap Z (-x) (C.F (r₂ • (-x)))) : r₁ = 1 ∧ r₂ = 1 := by
  have hσr' : Z.σr ∈ Ioc 0 R.σmax := ⟨hσr.1, hσr.2.le⟩
  have hx' := neg_unitCircle hx
  have hτ := R.norm_τS hx hσr'
  have hτ' := R.norm_τS hx' hσr'
  have hC : R.nmapC Z x (C.F (r₁ • x)) = R.nmapC Z (-x) (C.F (r₂ • (-x))) := by
    rw [← CollarData.cz_nmap, ← CollarData.cz_nmap, he]
  have hN : planeNormSq (R.nmap Z x (C.F (r₁ • x))) =
      planeNormSq (R.nmap Z (-x) (C.F (r₂ • (-x)))) := by rw [he]
  set σ₁ := planeNormSq (C.F (r₁ • x))
  set σ₂ := planeNormSq (C.F (r₂ • (-x)))
  have hg1 : gsl (C := C) x r₁ = σ₁ := rfl
  have hg2 : gsl (C := C) (-x) r₂ = σ₂ := rfl
  rcases le_or_gt σ₁ Z.σb with h1 | h1 <;> rcases le_or_gt σ₂ Z.σb with h2 | h2
  · -- both in the projection zone: opposite components along `τ`
    have e1 := R.re_nmap_slice hx hσr (r := r₁) (h1.trans Z.h1.le)
    have e2 := R.re_nmap_slice hx' hσr (r := r₂) (h2.trans Z.h1.le)
    rw [← hC, R.τS_neg hx hσr', map_neg, mul_neg, Complex.neg_re] at e2
    have hc1 : 0 < ‖R.cb Z.σr x‖ := norm_pos_iff.2 (R.cb_ne hx hσr')
    have hc2 : 0 < ‖R.cb Z.σr (-x)‖ := norm_pos_iff.2 (R.cb_ne hx' hσr')
    have n1 := R.hs_nonneg hx hσr' hr₁
    have n2 := R.hs_nonneg hx' hσr' hr₂
    have q1 : 0 ≤ R.hs Z.σr x r₁ / ‖R.cb Z.σr x‖ := div_nonneg n1 hc1.le
    have q2 : 0 ≤ R.hs Z.σr (-x) r₂ / ‖R.cb Z.σr (-x)‖ := div_nonneg n2 hc2.le
    have z1 : R.hs Z.σr x r₁ / ‖R.cb Z.σr x‖ = 0 := by linarith
    have z2 : R.hs Z.σr (-x) r₂ / ‖R.cb Z.σr (-x)‖ = 0 := by linarith
    rw [div_eq_zero_iff] at z1 z2
    exact ⟨R.hs_eq_zero hx hσr' hr₁ (z1.resolve_right hc1.ne'),
      R.hs_eq_zero hx' hσr' hr₂ (z2.resolve_right hc2.ne')⟩
  · exfalso
    have k1 : planeNormSq (R.nmap Z x (C.F (r₁ • x))) ≤ σ₁ := by
      rw [CollarData.planeNormSq_nmap]; exact CollarData.norm_nmapC_le hτ
    rw [hN, CollarData.planeNormSq_nmap_of_ge_b h2.le] at k1
    linarith
  · exfalso
    have k2 : planeNormSq (R.nmap Z (-x) (C.F (r₂ • (-x)))) ≤ σ₂ := by
      rw [CollarData.planeNormSq_nmap]; exact CollarData.norm_nmapC_le hτ'
    rw [← hN, CollarData.planeNormSq_nmap_of_ge_b h1.le] at k2
    linarith
  · exfalso
    rw [CollarData.planeNormSq_nmap_of_ge_b h1.le, CollarData.planeNormSq_nmap_of_ge_b h2.le] at hN
    -- equal levels `σ = σ₁ = σ₂ > σ_b`
    have hr₁1 : r₁ < 1 := by
      rcases eq_or_lt_of_le hr₁.2 with h | h
      · exfalso; rw [← hg1, h, gsl_one hx] at h1; linarith [Z.h0]
      · exact h
    have hr₂1 : r₂ < 1 := by
      rcases eq_or_lt_of_le hr₂.2 with h | h
      · exfalso; rw [← hg2, h, gsl_one hx'] at h2; linarith [Z.h0]
      · exact h
    have hr₁0 : 0 < r₁ := by linarith [hr₁.1, R.hδ1]
    have hr₂0 : 0 < r₂ := by linarith [hr₂.1, R.hδ1]
    rcases le_or_gt Z.σ₂ σ₁ with h3 | h3
    · -- unrotated: the original sheets are disjoint
      rw [CollarData.nmap_of_ge h3, CollarData.nmap_of_ge (hN ▸ h3)] at he
      obtain ⟨hz, ht⟩ := R.tube x hx r₁ hr₁
      obtain ⟨hz', ht'⟩ := R.tube (-x) hx' r₂ hr₂
      exact sheets_disjoint C hx hr₁0 hr₁1 hr₂0 hr₂.2 hz ht hz' ht' he.symm
    · -- partially rotated
      set σ := σ₁
      have hσ : σ ∈ Ioo 0 R.σmax := ⟨by linarith [Z.h0], by linarith [Z.h1, Z.h2]⟩
      have hσI : σ ∈ Icc 0 R.σmax := Ioo_subset_Icc_self hσ
      have hl1 : R.lev x σ = r₁ := R.lev_eq hx hσI hr₁ hg1
      have hl2 : R.lev (-x) σ = r₂ := R.lev_eq hx' hσI hr₂ (hg2.trans hN.symm)
      have hp1 : cz (R.pt x σ) = cz (C.F (r₁ • x)) := by rw [CollarData.pt, hl1]
      have hp2 : cz (R.pt (-x) σ) = cz (C.F (r₂ • (-x))) := by rw [CollarData.pt, hl2]
      set b := cut Z.σ₁ Z.σ₂ σ
      have hb : b ∈ Icc (0 : ℝ) 1 := ⟨cut_nonneg _ _ _, cut_le_one _ _ _⟩
      rw [CollarData.nmapC_of_ge_b h1.le, CollarData.nmapC_of_ge_b (hN ▸ h1.le)] at hC
      simp only [CollarData.rotM] at hC
      rw [← hN, R.ΓS_neg hx hσr', CollarData.ΓS_circle hx] at hC
      set G := R.Γ Z.σr x
      have hne : cz (C.F (r₁ • x)) ≠ 0 := by rw [← hp1]; exact R.pt_ne_zero hx ⟨hσ.1, hσ.2.le⟩
      have hrat : R.ratio x σ = Complex.exp (((b * G : ℝ) : ℂ) * Complex.I) := by
        rw [CollarData.ratio, hp1, hp2, div_eq_iff hne]
        have hsplit : Complex.exp (((b * G : ℝ) : ℂ) * Complex.I) =
            Complex.exp (((b * G / 2 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((b * G / 2 : ℝ) : ℂ) * Complex.I) := by
          rw [← Complex.exp_add]; congr 1; push_cast; ring
        have hinv : Complex.exp (((b * -G / 2 : ℝ) : ℂ) * Complex.I) *
            Complex.exp (((b * G / 2 : ℝ) : ℂ) * Complex.I) = 1 := by
          rw [← Complex.exp_add, ← Complex.exp_zero]; congr 1; push_cast; ring
        rw [hsplit]
        calc cz (C.F (r₂ • -x))
            = (Complex.exp (((b * -G / 2 : ℝ) : ℂ) * Complex.I) *
                Complex.exp (((b * G / 2 : ℝ) : ℂ) * Complex.I)) * cz (C.F (r₂ • -x)) := by
              rw [hinv, one_mul]
          _ = Complex.exp (((b * G / 2 : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (((b * -G / 2 : ℝ) : ℂ) * Complex.I) * cz (C.F (r₂ • -x))) := by ring
          _ = Complex.exp (((b * G / 2 : ℝ) : ℂ) * Complex.I) *
                (Complex.exp (((b * G / 2 : ℝ) : ℂ) * Complex.I) * cz (C.F (r₁ • x))) := by
              rw [← hC]
          _ = _ := by ring
      exact R.ratio_ne_rot hx hσ hσr hb hrat

end RoundData

end

end Rounding

end

section
-- from Scratch/RD25.lean

/-!
# Collar rounding, part 25: the polar collar and the rounding map in tube coordinates

* `RoundSetup`: rounding data whose collar `1 - δ ≤ |u|² ≤ 1` lies in the collar chart domain
  and in the tube; on it every disk point has polar form `u = inv(|u|² • x)`, `x = P u` unit,
  with normal part `N u = F(|u|² • x)`.
* `Rq`: the rounding map acting on tube coordinates, `(x, n) ↦ (x, nmap x n)`.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

namespace RoundData

variable (R : RoundData C)

end RoundData

/-- Rounding data with a polar collar. -/
structure RoundSetup (C : Collar D) extends RoundData C where
  collar : ∀ u : Plane, planeNormSq u ∈ Icc (1 - δ) 1 →
    u ∈ C.U ∧ D.disk u ∈ Tm D.disk '' (Rounding.tube D).U

namespace RoundSetup

variable (S : RoundSetup C)

/-- **Polar form of collar points.** -/
lemma polar {u : Plane} (hu : planeNormSq u ∈ Icc (1 - S.δ) 1) :
    P D u ∈ unitCircle ∧ Φ D u = planeNormSq u • P D u ∧ C.inv (planeNormSq u • P D u) = u ∧
      N D u = C.F (planeNormSq u • P D u) ∧ u ∈ closedUnitDisk ∧
        D.disk u ∈ Tm D.disk '' (tube D).U ∧ u ∈ C.U := by
  obtain ⟨hU, hW⟩ := S.collar u hu
  have hd : u ∈ closedUnitDisk := hu.2
  have hP : planeNormSq (P D u) = 1 := P_unit hd hW
  have hPn : Pn D u = P D u := nz_of_unit hP
  have hΦ : Φ D u = planeNormSq u • P D u := by rw [Φ, hPn]
  have hinv : C.inv (planeNormSq u • P D u) = u := by rw [← hΦ]; exact C.inv_Φ hU
  refine ⟨hP, hΦ, hinv, ?_, hd, hW, hU⟩
  rw [Collar.F, hinv]

end RoundSetup

/-! ### The rounding map on tube coordinates -/

/-- The normal part of a tube parameter. -/
def nP (q : Phase) : Plane := ![q 2, q 3]

lemma N_eq_nP (u : Plane) : N D u = nP (Q D u) := rfl

lemma nP_contDiff : ContDiff ℝ ∞ nP := by
  unfold nP; refine contDiff_pi.2 fun i => ?_; fin_cases i <;> simp <;> fun_prop

lemma nP_qOf (x : Plane) : nP (qOf x) = 0 := by
  ext i; fin_cases i <;> simp [nP, qOf]

namespace CollarData

variable (T : CollarData C) (Z : Zones)

/-- The rounding map on tube coordinates. -/
def Rq (q : Phase) : Phase :=
  ![q 0, q 1, T.nmap Z (pP q) (nP q) 0, T.nmap Z (pP q) (nP q) 1]

variable {T Z}

lemma pP_Rq (q : Phase) : pP (T.Rq Z q) = pP q := by
  ext i; fin_cases i <;> simp [Rq, pP]

lemma nP_Rq (q : Phase) : nP (T.Rq Z q) = T.nmap Z (pP q) (nP q) := by
  ext i; fin_cases i <;> simp [Rq, nP]

lemma Rq_eq_iff {q q' : Phase} : T.Rq Z q = q' ↔ pP q' = pP q ∧ nP q' = T.nmap Z (pP q) (nP q) := by
  constructor
  · rintro rfl; exact ⟨pP_Rq q, nP_Rq q⟩
  · rintro ⟨h1, h2⟩
    ext i; fin_cases i
    · have := congrFun h1 0; simp [pP] at this; simp [Rq, this]
    · have := congrFun h1 1; simp [pP] at this; simp [Rq, this]
    · have := congrFun h2 0; simp [nP] at this; simp [Rq, nP, this]
    · have := congrFun h2 1; simp [nP] at this; simp [Rq, nP, this]

lemma Rq_of_ge {q : Phase} (h : Z.σ₂ ≤ planeNormSq (nP q)) : T.Rq Z q = q := by
  rw [Rq_eq_iff, nmap_of_ge h]; exact ⟨rfl, rfl⟩

lemma Rq_qOf (x : Plane) : T.Rq Z (qOf x) = qOf x := by
  rw [Rq_eq_iff, nP_qOf, nmap_zero]; exact ⟨rfl, rfl⟩

lemma Rq_contDiffAt (hσr : Z.σr ∈ Ioo 0 T.σmax) {q₀ : Phase} (hq₀ : pP q₀ ∈ unitCircle) :
    ContDiffAt ℝ ∞ (T.Rq Z) q₀ := by
  have hm : ContDiffAt ℝ ∞ (fun q : Phase => T.nmap Z (pP q) (nP q)) q₀ := by
    have h1 := T.nmap_contDiffAt hσr (n₀ := nP q₀) hq₀
    have h2 : ContDiffAt ℝ ∞ (fun q : Phase => ((pP q, nP q) : Plane × Plane)) q₀ :=
      pP_contDiff.contDiffAt.prodMk nP_contDiff.contDiffAt
    have h3 : ContDiffAt ℝ ∞ ((fun p : Plane × Plane => T.nmap Z p.1 p.2) ∘
        (fun q : Phase => ((pP q, nP q) : Plane × Plane))) q₀ :=
      ContDiffAt.comp (g := fun p : Plane × Plane => T.nmap Z p.1 p.2)
        (f := fun q : Phase => ((pP q, nP q) : Plane × Plane)) q₀ h1 h2
    exact h3
  have hm2 := contDiffAt_pi.1 hm 0
  have hm3 := contDiffAt_pi.1 hm 1
  refine contDiffAt_pi.2 fun i => ?_
  fin_cases i
  · exact (contDiff_apply ℝ ℝ (0 : Fin 4)).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp [Rq])
  · exact (contDiff_apply ℝ ℝ (1 : Fin 4)).contDiffAt.congr_of_eventuallyEq
      (Eventually.of_forall fun q => by simp [Rq])
  · exact hm2.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [Rq])
  · exact hm3.congr_of_eventuallyEq (Eventually.of_forall fun q => by simp [Rq])

end CollarData

end

end Rounding

end

section
-- from Scratch/RD26.lean

/-!
# Collar rounding, part 26: the rounded disk; smoothness, sphere, boundary

`disk' u = Tm(Rq(Q u))` on the collar `|u|² > 1 - δ` and `D u` elsewhere. Since the rounding
map is the identity at levels `σ ≥ σ₂` and the inner half of the collar has level
`≥ (δ m / 2)² > σ₂`, `disk'` agrees with `D` on `|u|² < 1 - δ/2`.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

namespace RoundSetup

variable (S : RoundSetup C) (Z : Zones)

/-- **The rounded disk.** -/
def disk' (u : Plane) : Phase :=
  if 1 - S.δ < planeNormSq u then Tm D.disk (S.Rq Z (Q D u)) else D.disk u

variable {Z}

lemma disk'_of_collar {u : Plane} (h : 1 - S.δ < planeNormSq u) :
    S.disk' Z u = Tm D.disk (S.Rq Z (Q D u)) := by rw [disk', if_pos h]

lemma disk'_of_inner {u : Plane} (h : planeNormSq u ≤ 1 - S.δ) : S.disk' Z u = D.disk u := by
  rw [disk', if_neg (not_lt.2 h)]

/-- The inner half of the collar has large level. -/
lemma level_lower {u : Plane} (hu : planeNormSq u ∈ Icc (1 - S.δ) (1 - S.δ / 2)) :
    (S.δ * S.m / 2) ^ 2 ≤ planeNormSq (N D u) := by
  have hu' : planeNormSq u ∈ Icc (1 - S.δ) 1 := ⟨hu.1, by linarith [hu.2, S.hδ]⟩
  obtain ⟨hx, -, -, hN, -⟩ := S.polar hu'
  have hlow := S.lower _ hx _ hu'
  rw [← hN] at hlow
  have h2 := sq_norm_le_planeNormSq (N D u)
  have hpos : 0 ≤ (1 - planeNormSq u) * S.m := by
    have := S.hm; have : 0 ≤ 1 - planeNormSq u := by linarith [hu.2, S.hδ]
    positivity
  have h3 : S.δ * S.m / 2 ≤ (1 - planeNormSq u) * S.m := by
    have := S.hm; nlinarith [hu.2]
  have h4 : 0 ≤ S.δ * S.m / 2 := by have := S.hm; have := S.hδ; positivity
  nlinarith

/-- On the collar, the rounded disk is the original one where the level is at least `σ₂`. -/
lemma disk'_unmod {u : Plane} (hu : planeNormSq u ∈ Icc (1 - S.δ) 1)
    (hσ : Z.σ₂ ≤ planeNormSq (N D u)) : Tm D.disk (S.Rq Z (Q D u)) = D.disk u := by
  obtain ⟨-, -, -, -, -, hW, -⟩ := S.polar hu
  rw [CollarData.Rq_of_ge hσ]; exact (Tm_Q hW).1

/-- **The rounded disk agrees with `D` away from the outer half of the collar.** -/
lemma disk'_eq_inner (hZ : Z.σ₂ < (S.δ * S.m / 2) ^ 2) {u : Plane}
    (hu : planeNormSq u < 1 - S.δ / 2) : S.disk' Z u = D.disk u := by
  rcases le_or_gt (planeNormSq u) (1 - S.δ) with h | h
  · exact S.disk'_of_inner h
  · rw [S.disk'_of_collar h]
    have hI : planeNormSq u ∈ Icc (1 - S.δ) (1 - S.δ / 2) := ⟨h.le, hu.le⟩
    exact S.disk'_unmod ⟨h.le, by linarith [hu, S.hδ]⟩ (hZ.le.trans (S.level_lower hI))

/-- The collar formula is smooth at collar points of the disk. -/
lemma collar_contDiffAt (hσr : Z.σr ∈ Ioo 0 S.σmax) {u : Plane}
    (hu : planeNormSq u ∈ Icc (1 - S.δ) 1) :
    ContDiffAt ℝ ∞ (fun v => Tm D.disk (S.Rq Z (Q D v))) u := by
  obtain ⟨hx, -, -, -, hd, hW, -⟩ := S.polar hu
  have hQ := Q_contDiffAt_int hd hW
  have hR := CollarData.Rq_contDiffAt (T := S.toCollarData) hσr (q₀ := Q D u) hx
  have hne : planeNormSq (pP (S.Rq Z (Q D u))) ≠ 0 := by
    rw [CollarData.pP_Rq, show pP (Q D u) = P D u from rfl, show planeNormSq (P D u) = 1 from hx]
    norm_num
  have hT := Tm_contDiffAt (tknot D) hne
  exact hT.comp u (hR.comp u hQ)

/-- **Smoothness.** -/
theorem disk'_smooth (hσr : Z.σr ∈ Ioo 0 S.σmax) (hZ : Z.σ₂ < (S.δ * S.m / 2) ^ 2) {u : Plane}
    (hu : u ∈ closedUnitDisk) : ContDiffAt ℝ ∞ (S.disk' Z) u := by
  have hcont : Continuous planeNormSq := planeNormSq_contDiff.continuous
  rcases lt_or_ge (1 - S.δ) (planeNormSq u) with h | h
  · have hev : S.disk' Z =ᶠ[𝓝 u] fun v => Tm D.disk (S.Rq Z (Q D v)) := by
      filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds h)] with v hv
      exact S.disk'_of_collar hv
    exact (S.collar_contDiffAt hσr ⟨h.le, hu⟩).congr_of_eventuallyEq hev
  · have h' : planeNormSq u < 1 - S.δ / 2 := by linarith [S.hδ]
    have hev : S.disk' Z =ᶠ[𝓝 u] D.disk := by
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds h')] with v hv
      exact S.disk'_eq_inner hZ hv
    exact (D.smooth u hu).congr_of_eventuallyEq hev

/-- **Sphere.** -/
theorem disk'_sphere {u : Plane} (hu : u ∈ closedUnitDisk) : S.disk' Z u ∈ unitThreeSphere := by
  rcases lt_or_ge (1 - S.δ) (planeNormSq u) with h | h
  · rw [S.disk'_of_collar h]
    obtain ⟨hx, -⟩ := S.polar ⟨h.le, hu⟩
    have hne : planeNormSq (pP (S.Rq Z (Q D u))) = 1 := by
      rw [CollarData.pP_Rq]; exact hx
    rw [mem_sphere_iff, Tm_nrm (tknot D) (by rw [hne]; norm_num), hne]
  · rw [S.disk'_of_inner h]; exact D.sphere u hu

/-- On the circle the rounded disk is the original one. -/
lemma disk'_circle {u : Plane} (hu : u ∈ unitCircle) : S.disk' Z u = D.disk u := by
  have h1 : 1 - S.δ < planeNormSq u := by rw [show planeNormSq u = 1 from hu]; linarith [S.hδ]
  rw [S.disk'_of_collar h1, Q_circle D hu, CollarData.Rq_qOf, Tm_qOf (tknot D) hu]

/-- **Boundary.** -/
theorem disk'_boundary : S.disk' Z '' unitCircle = K :=
  (image_congr fun u hu => S.disk'_circle hu).trans D.boundary

/-- A great-circle curve through a circle point. -/
lemma circle_curve {u : Plane} (hu : u ∈ unitCircle) (t : ℝ) :
    Real.cos t • u + Real.sin t • circleTangent u ∈ unitCircle := by
  have h : u 0 ^ 2 + u 1 ^ 2 = 1 := hu
  show planeNormSq _ = 1
  simp only [planeNormSq, circleTangent, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  simp
  have := Real.sin_sq_add_cos_sq t
  nlinarith [h]

lemma circle_curve_hasDerivAt (u : Plane) :
    HasDerivAt (fun t : ℝ => Real.cos t • u + Real.sin t • circleTangent u) (circleTangent u) 0 := by
  have h1 := (Real.hasDerivAt_cos 0).smul_const u
  have h2 := (Real.hasDerivAt_sin 0).smul_const (circleTangent u)
  have := h1.add h2
  simp only [Real.sin_zero, Real.cos_zero, neg_zero, zero_smul, one_smul, zero_add] at this
  exact this

/-- Maps agreeing on the circle have the same tangential derivative. -/
lemma fderiv_tangent_eq {f g : Plane → Phase} {u : Plane} (hu : u ∈ unitCircle)
    (hf : DifferentiableAt ℝ f u) (hg : DifferentiableAt ℝ g u)
    (hfg : ∀ v ∈ unitCircle, f v = g v) :
    fderiv ℝ f u (circleTangent u) = fderiv ℝ g u (circleTangent u) := by
  set c : ℝ → Plane := fun t => Real.cos t • u + Real.sin t • circleTangent u
  have hc0 : c 0 = u := by simp [c]
  have hcd := circle_curve_hasDerivAt u
  have hf' : HasFDerivAt f (fderiv ℝ f u) (c 0) := by rw [hc0]; exact hf.hasFDerivAt
  have hg' : HasFDerivAt g (fderiv ℝ g u) (c 0) := by rw [hc0]; exact hg.hasFDerivAt
  have h1 : HasDerivAt (f ∘ c) (fderiv ℝ f u (circleTangent u)) 0 := hf'.comp_hasDerivAt 0 hcd
  have h2 : HasDerivAt (g ∘ c) (fderiv ℝ g u (circleTangent u)) 0 := hg'.comp_hasDerivAt 0 hcd
  have he : f ∘ c = g ∘ c := funext fun t => hfg _ (circle_curve hu t)
  rw [he] at h1
  exact h1.unique h2

/-- **Positive boundary.** -/
theorem disk'_positive_boundary (hσr : Z.σr ∈ Ioo 0 S.σmax) (hZ : Z.σ₂ < (S.δ * S.m / 2) ^ 2)
    {u : Plane} (hu : u ∈ unitCircle) :
    0 < phaseRadialContact (S.disk' Z u) (fderiv ℝ (S.disk' Z) u (circleTangent u)) := by
  have hd := unitCircle_sub hu
  have he := fderiv_tangent_eq hu ((S.disk'_smooth hσr hZ hd).differentiableAt (by simp))
    ((D.smooth u hd).differentiableAt (by simp)) fun v hv => S.disk'_circle hv
  rw [he, S.disk'_circle hu]
  exact D.positive_boundary u hu

end RoundSetup

end

end Rounding

end

section
-- from Scratch/RD27.lean

/-!
# Collar rounding, part 27: injectivity and antipodal fibres of the rounded disk

* `tube_product`: tube parameters over the circle with small normal part lie in the tube.
* `deep_sep`: inner disk points stay away from tube points with small normal part.
* `disk'_injective`, `disk'_antipodal`.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

/-- A tube parameter from slice and normal parts. -/
def mkq (x n : Plane) : Phase := ![x 0, x 1, n 0, n 1]

lemma pP_mkq (x n : Plane) : pP (mkq x n) = x := by ext i; fin_cases i <;> simp [pP, mkq]
lemma nP_mkq (x n : Plane) : nP (mkq x n) = n := by ext i; fin_cases i <;> simp [nP, mkq]
lemma mkq_eta (q : Phase) : mkq (pP q) (nP q) = q := by ext i; fin_cases i <;> simp [pP, nP, mkq]
lemma mkq_zero (x : Plane) : mkq x 0 = qOf x := by ext i; fin_cases i <;> simp [mkq, qOf]
lemma σq_mkq (x n : Plane) : σq (mkq x n) = mkq (-x) n := by
  ext i; fin_cases i <;> simp [σq, mkq]

namespace RoundSetup

variable (S : RoundSetup C) {Z : Zones}

lemma σmax_eq : S.σmax = (S.δ * S.m) ^ 2 := rfl

lemma σ₂_lt_σmax (hZ : Z.σ₂ < (S.δ * S.m / 2) ^ 2) : Z.σ₂ < S.σmax := by
  rw [σmax_eq]
  have h : 0 ≤ S.δ * S.m := by have := S.hδ; have := S.hm; positivity
  nlinarith

/-- The rounded tube parameter in polar form. -/
lemma Rq_polar {u : Plane} (hu : planeNormSq u ∈ Icc (1 - S.δ) 1) :
    S.Rq Z (Q D u) = mkq (P D u) (S.nmap Z (P D u) (C.F (planeNormSq u • P D u))) := by
  obtain ⟨-, -, -, hN, -⟩ := S.polar hu
  rw [← mkq_eta (S.Rq Z (Q D u)), CollarData.pP_Rq, CollarData.nP_Rq, ← N_eq_nP, hN]
  rfl

/-- A collar point is either unmodified or has small rounded normal part. -/
lemma collar_dichotomy (hσr : Z.σr ∈ Ioc 0 S.σmax) {u : Plane}
    (hu : planeNormSq u ∈ Icc (1 - S.δ) 1) :
    Tm D.disk (S.Rq Z (Q D u)) = D.disk u ∨
      ∃ n : Plane, planeNormSq n < Z.σ₂ ∧ S.Rq Z (Q D u) = mkq (P D u) n := by
  rcases le_or_gt Z.σ₂ (planeNormSq (N D u)) with h | h
  · exact Or.inl (S.disk'_unmod hu h)
  · right
    obtain ⟨hx, -, -, hN, -⟩ := S.polar hu
    refine ⟨_, ?_, S.Rq_polar hu⟩
    rw [CollarData.planeNormSq_nmap]
    exact lt_of_le_of_lt (CollarData.norm_nmapC_le (S.norm_τS hx hσr)) (hN ▸ h)

lemma Rq_mem (hσr : Z.σr ∈ Ioc 0 S.σmax)
    (hU : ∀ x ∈ unitCircle, ∀ n : Plane, planeNormSq n < Z.σ₂ → mkq x n ∈ (tube D).U)
    {u : Plane} (hu : planeNormSq u ∈ Icc (1 - S.δ) 1) : S.Rq Z (Q D u) ∈ (tube D).U := by
  obtain ⟨hx, -, -, hN, -, hW, -⟩ := S.polar hu
  rcases le_or_gt Z.σ₂ (planeNormSq (N D u)) with h | h
  · rw [CollarData.Rq_of_ge h]; exact (Tm_Q hW).2
  · rw [S.Rq_polar hu]
    refine hU _ hx _ ?_
    rw [CollarData.planeNormSq_nmap]
    exact lt_of_le_of_lt (CollarData.norm_nmapC_le (S.norm_τS hx hσr)) (hN ▸ h)

/-- Hypotheses on the zones for injectivity. -/
structure ZoneOK (S : RoundSetup C) (Z : Zones) : Prop where
  σr : Z.σr ∈ Ioo 0 S.σmax
  inner : Z.σ₂ < (S.δ * S.m / 2) ^ 2
  tubeU : ∀ x ∈ unitCircle, ∀ n : Plane, planeNormSq n < Z.σ₂ → mkq x n ∈ (tube D).U
  deep : ∀ v ∈ closedUnitDisk, planeNormSq v ≤ 1 - S.δ → ∀ x ∈ unitCircle, ∀ n : Plane,
    planeNormSq n < Z.σ₂ → D.disk v ≠ Tm D.disk (mkq x n)

variable {S}

lemma ZoneOK.σr' (hZ : ZoneOK S Z) : Z.σr ∈ Ioc 0 S.σmax := ⟨hZ.σr.1, hZ.σr.2.le⟩

/-- From `r = 1` in polar form, the point is on the circle. -/
lemma polar_one {u : Plane} (hu : planeNormSq u ∈ Icc (1 - S.δ) 1) (h1 : planeNormSq u = 1) :
    u = P D u := by
  obtain ⟨hx, -, hinv, -⟩ := S.polar hu
  rw [h1, one_smul, C.inv_circle hx] at hinv
  exact hinv.symm

/-- **Injectivity of the rounded disk.** -/
theorem disk'_injective (hZ : ZoneOK S Z) : InjOn (S.disk' Z) closedUnitDisk := by
  intro u hu v hv he
  have hσb := hZ.σr'
  rcases lt_or_ge (1 - S.δ) (planeNormSq u) with hu1 | hu1 <;>
    rcases lt_or_ge (1 - S.δ) (planeNormSq v) with hv1 | hv1
  · -- both in the collar
    have hu' : planeNormSq u ∈ Icc (1 - S.δ) 1 := ⟨hu1.le, hu⟩
    have hv' : planeNormSq v ∈ Icc (1 - S.δ) 1 := ⟨hv1.le, hv⟩
    rw [S.disk'_of_collar hu1, S.disk'_of_collar hv1] at he
    have hq := (tube D).inj (S.Rq_mem hσb hZ.tubeU hu') (S.Rq_mem hσb hZ.tubeU hv') he
    rw [S.Rq_polar hu', S.Rq_polar hv'] at hq
    have hx : P D u = P D v := by have := congrArg pP hq; rwa [pP_mkq, pP_mkq] at this
    have hn := congrArg nP hq
    rw [nP_mkq, nP_mkq, ← hx] at hn
    obtain ⟨hxc, -, hinvu, -⟩ := S.polar hu'
    obtain ⟨-, -, hinvv, -⟩ := S.polar hv'
    have hr := S.slice_inj hxc hZ.σr hu' hv' hn
    rw [← hinvu, ← hinvv, hr, hx]
  · -- `u` in the collar, `v` inner
    have hu' : planeNormSq u ∈ Icc (1 - S.δ) 1 := ⟨hu1.le, hu⟩
    rw [S.disk'_of_collar hu1, S.disk'_of_inner hv1] at he
    rcases S.collar_dichotomy hσb hu' with h | ⟨n, hn, hR⟩
    · exact D.injective hu hv (h.symm.trans he)
    · obtain ⟨hxc, -⟩ := S.polar hu'
      rw [hR] at he
      exact absurd he.symm (hZ.deep v hv hv1 _ hxc n hn)
  · -- `u` inner, `v` in the collar
    have hv' : planeNormSq v ∈ Icc (1 - S.δ) 1 := ⟨hv1.le, hv⟩
    rw [S.disk'_of_inner hu1, S.disk'_of_collar hv1] at he
    rcases S.collar_dichotomy hσb hv' with h | ⟨n, hn, hR⟩
    · exact D.injective hu hv (he.trans h)
    · obtain ⟨hxc, -⟩ := S.polar hv'
      rw [hR] at he
      exact absurd he (hZ.deep u hu hu1 _ hxc n hn)
  · rw [S.disk'_of_inner hu1, S.disk'_of_inner hv1] at he
    exact D.injective hu hv he

lemma neg_Tm_mkq {x n : Plane} (hx : x ∈ unitCircle) :
    -Tm D.disk (mkq x n) = Tm D.disk (mkq (-x) n) := by
  have hne : planeNormSq (pP (mkq x n)) ≠ 0 := by
    rw [pP_mkq, show planeNormSq x = 1 from hx]; norm_num
  rw [← σq_mkq, Tm_σq (tknot D) hne]

/-- **Antipodal fibres of the rounded disk.** -/
theorem disk'_antipodal (hZ : ZoneOK S Z) {u v : Plane} (hu : u ∈ closedUnitDisk)
    (hv : v ∈ closedUnitDisk) :
    S.disk' Z u = -S.disk' Z v ↔ u ∈ unitCircle ∧ v ∈ unitCircle ∧ v = -u := by
  have hσb := hZ.σr'
  constructor
  swap
  · rintro ⟨hu', hv', rfl⟩
    rw [S.disk'_circle hu', S.disk'_circle hv']
    exact (D.antipodal_fibers u hu (-u) hv).2 ⟨hu', hv', rfl⟩
  intro he
  rcases lt_or_ge (1 - S.δ) (planeNormSq u) with hu1 | hu1 <;>
    rcases lt_or_ge (1 - S.δ) (planeNormSq v) with hv1 | hv1
  · -- both in the collar
    have hu' : planeNormSq u ∈ Icc (1 - S.δ) 1 := ⟨hu1.le, hu⟩
    have hv' : planeNormSq v ∈ Icc (1 - S.δ) 1 := ⟨hv1.le, hv⟩
    rw [S.disk'_of_collar hu1, S.disk'_of_collar hv1, S.Rq_polar hv'] at he
    obtain ⟨hxu, -, hinvu, -⟩ := S.polar hu'
    obtain ⟨hxv, -, hinvv, -⟩ := S.polar hv'
    rw [neg_Tm_mkq hxv] at he
    have hmem2' : mkq (-P D v) (S.nmap Z (P D v) (C.F (planeNormSq v • P D v))) ∈ (tube D).U := by
      rw [← σq_mkq, ← S.Rq_polar hv']; exact (tube D).symm _ (S.Rq_mem hσb hZ.tubeU hv')
    have hq := (tube D).inj (S.Rq_mem hσb hZ.tubeU hu') hmem2' he
    rw [S.Rq_polar hu'] at hq
    have hx : P D u = -P D v := by have := congrArg pP hq; rwa [pP_mkq, pP_mkq] at this
    have hn := congrArg nP hq
    rw [nP_mkq, nP_mkq] at hn
    have hxv' : P D v = -P D u := by rw [hx, neg_neg]
    rw [hxv'] at hn
    obtain ⟨hr1, hr2⟩ := S.slice_disj hxu hZ.σr (S.σ₂_lt_σmax hZ.inner) hu' hv' hn
    have hu_eq := polar_one hu' hr1
    have hv_eq := polar_one hv' hr2
    refine ⟨hr1, hr2, ?_⟩
    rw [hv_eq, hxv', ← hu_eq]
  · -- `u` in the collar, `v` inner
    have hu' : planeNormSq u ∈ Icc (1 - S.δ) 1 := ⟨hu1.le, hu⟩
    rw [S.disk'_of_collar hu1, S.disk'_of_inner hv1] at he
    rcases S.collar_dichotomy hσb hu' with h | ⟨n, hn, hR⟩
    · rw [h] at he; exact (D.antipodal_fibers u hu v hv).1 he
    · obtain ⟨hxc, -⟩ := S.polar hu'
      rw [hR] at he
      have : D.disk v = Tm D.disk (mkq (-P D u) n) := by rw [← neg_Tm_mkq hxc, he, neg_neg]
      exact absurd this (hZ.deep v hv hv1 _ (neg_unitCircle hxc) n hn)
  · -- `u` inner, `v` in the collar
    have hv' : planeNormSq v ∈ Icc (1 - S.δ) 1 := ⟨hv1.le, hv⟩
    rw [S.disk'_of_inner hu1, S.disk'_of_collar hv1] at he
    rcases S.collar_dichotomy hσb hv' with h | ⟨n, hn, hR⟩
    · rw [h] at he; exact (D.antipodal_fibers u hu v hv).1 he
    · obtain ⟨hxc, -⟩ := S.polar hv'
      rw [hR, neg_Tm_mkq hxc] at he
      exact absurd he (hZ.deep u hu hu1 _ (neg_unitCircle hxc) n hn)
  · rw [S.disk'_of_inner hu1, S.disk'_of_inner hv1] at he
    exact (D.antipodal_fibers u hu v hv).1 he

end RoundSetup

end

end Rounding

end

section
-- from Scratch/RD28.lean

/-!
# Collar rounding, part 28: the rounded disk is an immersion

* `Tm_fderiv_injective`: the tube map is an immersion on the tube parameters.
* The reference data `ΓS`, `τS`, hence the normal map, depend on the slice point only through
  its direction (`nmap_nz`).
* `slice_deriv_ne`: the rounded slice `r ↦ nmap x (F(r x))` has nonvanishing derivative.
* `disk'_immersion`.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

/-- The tube map is an immersion on the tube parameters. -/
lemma Tm_fderiv_injective {q : Phase} (hq : q ∈ (tube D).U) :
    Function.Injective (fderiv ℝ (Tm D.disk) q) := by
  have hT := (Tm_contDiffAt (tknot D) ((tube D).shell_ne hq)).differentiableAt (by simp)
  have hg := ((tube D).smooth _ ⟨q, hq, rfl⟩).differentiableAt (by simp)
  have hev : (tube D).g ∘ Tm D.disk =ᶠ[𝓝 q] id := by
    filter_upwards [(tube D).isOpen.mem_nhds hq] with p hp
    exact (tube D).left p hp
  have hcomp := hg.hasFDerivAt.comp q hT.hasFDerivAt
  have hid : HasFDerivAt ((tube D).g ∘ Tm D.disk) (ContinuousLinearMap.id ℝ Phase) q :=
    (hasFDerivAt_id q).congr_of_eventuallyEq hev
  have heq := hcomp.unique hid
  intro v w hvw
  have := congrArg (fun L : Phase →L[ℝ] Phase => L v) heq
  have h2 := congrArg (fun L : Phase →L[ℝ] Phase => L w) heq
  simp only [ContinuousLinearMap.coe_comp', Function.comp_apply,
    ContinuousLinearMap.id_apply] at this h2
  rw [← this, ← h2, hvw]

/-- The normal part as a continuous linear map. -/
def nPL : Phase →L[ℝ] Plane :=
  ⟨⟨⟨fun q => ![q 2, q 3], fun a b => by ext i; fin_cases i <;> simp⟩,
    fun c a => by ext i; fin_cases i <;> simp⟩, by fun_prop⟩

lemma nPL_apply (q : Phase) : nPL q = nP q := rfl

lemma nz_nz {y : Plane} (hy : planeNormSq y ≠ 0) : nz (nz y) = nz y :=
  nz_of_unit (planeNormSq_nz hy)

namespace CollarData

variable (T : CollarData C)

lemma ptS_congr (σb : ℝ) {y y' : Plane} (h : nz y = nz y') : T.ptS σb y = T.ptS σb y' := by
  simp only [ptS, h]

lemma ratioS_nz (σb : ℝ) {y : Plane} (hy : planeNormSq y ≠ 0) :
    T.ratioS σb y = T.ratioS σb (nz y) := by
  have h1 : nz (-y) = nz (-nz y) := by rw [nz_neg, nz_neg, nz_nz hy]
  simp only [ratioS, T.ptS_congr σb h1, T.ptS_congr σb (nz_nz hy).symm]

lemma ΓS_nz (σb : ℝ) {y : Plane} (hy : planeNormSq y ≠ 0) : T.ΓS σb y = T.ΓS σb (nz y) := by
  simp only [ΓS, T.ratioS_nz σb hy]

lemma τS_nz (σb : ℝ) {y : Plane} (hy : planeNormSq y ≠ 0) : T.τS σb y = T.τS σb (nz y) := by
  simp only [τS, T.ΓS_nz σb hy, T.ptS_congr σb (nz_nz hy).symm]

lemma nmap_nz (Z : Zones) {y : Plane} (hy : planeNormSq y ≠ 0) (n : Plane) :
    T.nmap Z y n = T.nmap Z (nz y) n := by
  simp only [nmap, nmapC, rotM, T.ΓS_nz Z.σr hy, T.τS_nz Z.σr hy]

end CollarData

namespace RoundData

variable (R : RoundData C) {Z : Zones}

/-- **The rounded slice has nonvanishing derivative.** -/
theorem slice_deriv_ne {x : Plane} (hx : x ∈ unitCircle) (hσr : Z.σr ∈ Ioo 0 R.σmax) {r₀ : ℝ}
    (hr₀ : r₀ ∈ Icc (1 - R.δ) 1) {ψ' : Plane}
    (hψ : HasDerivAt (fun r : ℝ => R.nmap Z x (C.F (r • x))) ψ' r₀) : ψ' ≠ 0 := by
  have hσr' : Z.σr ∈ Ioc 0 R.σmax := ⟨hσr.1, hσr.2.le⟩
  have hF := R.F_slice_hasDerivAt hx hr₀
  have hσc : ContinuousAt (fun r : ℝ => planeNormSq (C.F (r • x))) r₀ :=
    planeNormSq_contDiff.continuous.continuousAt.comp hF.continuousAt
  intro h0
  rw [h0] at hψ
  rcases lt_or_ge (planeNormSq (C.F (r₀ • x))) Z.σ₁ with h | h
  · -- full rotation near `r₀`: the `τ`-component is `hs / |cb|`
    have hev : (fun r : ℝ => (cz (R.nmap Z x (C.F (r • x))) * conj (R.τS Z.σr x)).re) =ᶠ[𝓝 r₀]
        fun r => R.hs Z.σr x r / ‖R.cb Z.σr x‖ := by
      filter_upwards [hσc.eventually (gt_mem_nhds h)] with r hr
      rw [CollarData.cz_nmap]; exact R.re_nmap_slice hx hσr hr.le
    have h1 : HasDerivAt (fun r : ℝ => (cz (R.nmap Z x (C.F (r • x))) * conj (R.τS Z.σr x)).re)
        0 r₀ := by
      have e1 := (DiskDyn.eC.symm.hasFDerivAt.comp_hasDerivAt r₀ hψ).mul_const (conj (R.τS Z.σr x))
      have e2 := Complex.reCLM.hasFDerivAt.comp_hasDerivAt r₀ e1
      exact e2.congr_deriv (by simp)
    have h2 := (R.hs_hasDerivAt Z.σr hx hr₀).div_const ‖R.cb Z.σr x‖
    have h3 := h1.congr_of_eventuallyEq hev.symm
    have heq := h2.unique h3
    have hc : 0 < ‖R.cb Z.σr x‖ := norm_pos_iff.2 (R.cb_ne hx hσr')
    have hm : 0 < R.mw / 2 := by have := R.hmw; positivity
    have hneg := re_mul_conj_neg (R.one_sub_lev_pos hx hσr') hm (R.Wc_lower hx) R.eps_nonneg
      R.eps_small (R.czdF_approx hx hr₀) (R.cb_approx hx hσr')
    have : (cz (fderiv ℝ C.F (r₀ • x) x) * conj (R.cb Z.σr x)).re / ‖R.cb Z.σr x‖ < 0 :=
      div_neg_of_neg_of_pos hneg hc
    linarith
  · -- partial rotation near `r₀`: the level is preserved
    have hb : Z.σb < planeNormSq (C.F (r₀ • x)) := lt_of_lt_of_le Z.h1 h
    have hr1 : r₀ < 1 := by
      rcases eq_or_lt_of_le hr₀.2 with he | he
      · exfalso; rw [he, one_smul, C.F_circle hx] at hb; simp [planeNormSq] at hb; linarith [Z.h0]
      · exact he
    have hev : (fun r : ℝ => planeNormSq (R.nmap Z x (C.F (r • x)))) =ᶠ[𝓝 r₀]
        gsl (C := C) x := by
      filter_upwards [hσc.eventually (lt_mem_nhds hb)] with r hr
      exact CollarData.planeNormSq_nmap_of_ge_b hr.le
    have h1 : HasDerivAt (fun r : ℝ => planeNormSq (R.nmap Z x (C.F (r • x)))) 0 r₀ := by
      have h2 := ((planeNormSq_contDiff.differentiable (by simp))
        (R.nmap Z x (C.F (r₀ • x)))).hasFDerivAt.comp_hasDerivAt r₀ hψ
      exact h2.congr_deriv (by simp)
    have h3 := h1.congr_of_eventuallyEq hev.symm
    have heq := (R.gsl_hasDerivAt hx hr₀).unique h3
    have := R.deriv_neg x hx r₀ ⟨hr₀.1, hr1⟩
    linarith

end RoundData

end

end Rounding

end

section
-- from Scratch/RD29.lean

/-!
# Collar rounding, part 29: the rounded disk is an immersion
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

namespace RoundSetup

variable {S : RoundSetup C} {Z : Zones}

/-- **Immersion.** -/
theorem disk'_immersion (hZ : ZoneOK S Z) {u : Plane} (hu : u ∈ closedUnitDisk) :
    Function.Injective (fderiv ℝ (S.disk' Z) u) := by
  have hσb := hZ.σr'
  have hcont : Continuous planeNormSq := planeNormSq_contDiff.continuous
  rcases lt_or_ge (planeNormSq u) (1 - S.δ / 2) with hin | hout
  · -- inner region: the rounded disk is `D` near `u`
    have hev : S.disk' Z =ᶠ[𝓝 u] D.disk := by
      filter_upwards [hcont.continuousAt.eventually (gt_mem_nhds hin)] with v hv
      exact S.disk'_eq_inner hZ.inner hv
    rw [hev.fderiv_eq]; exact D.immersion u hu
  -- collar region
  have hu1 : 1 - S.δ < planeNormSq u := by linarith [S.hδ]
  have hu' : planeNormSq u ∈ Icc (1 - S.δ) 1 := ⟨hu1.le, hu⟩
  obtain ⟨hx₀, hΦu, hinv, -, hd, hW, hU⟩ := S.polar hu'
  set r₀ := planeNormSq u
  set x₀ := P D u
  have hr₀ : 0 < r₀ := by linarith [S.hδ1]
  -- the collar formula and its derivative
  set G : Plane → Phase := fun v => Tm D.disk (S.Rq Z (Q D v))
  have hev : S.disk' Z =ᶠ[𝓝 u] G := by
    filter_upwards [hcont.continuousAt.eventually (lt_mem_nhds hu1)] with v hv
    exact S.disk'_of_collar hv
  have hQ := Q_contDiffAt_int hd hW
  have hRQ : ContDiffAt ℝ ∞ (fun v => S.Rq Z (Q D v)) u :=
    (CollarData.Rq_contDiffAt (T := S.toCollarData) hZ.σr (q₀ := Q D u) hx₀).comp u hQ
  have hmemU := S.Rq_mem hσb hZ.tubeU hu'
  have hTm : ContDiffAt ℝ ∞ (Tm D.disk) (S.Rq Z (Q D u)) :=
    Tm_contDiffAt (tknot D) ((tube D).shell_ne hmemU)
  set A := fderiv ℝ (fun v => S.Rq Z (Q D v)) u
  set B := fderiv ℝ (Tm D.disk) (S.Rq Z (Q D u))
  have hA : HasFDerivAt (fun v => S.Rq Z (Q D v)) A u := (hRQ.differentiableAt (by simp)).hasFDerivAt
  have hB : HasFDerivAt (Tm D.disk) B (S.Rq Z (Q D u)) := (hTm.differentiableAt (by simp)).hasFDerivAt
  have hG : HasFDerivAt G (B.comp A) u := by have := hB.comp u hA; exact this
  have hD' : fderiv ℝ (S.disk' Z) u = B.comp A := (hG.congr_of_eventuallyEq hev).fderiv
  have hBinj : Function.Injective B := Tm_fderiv_injective hmemU
  rw [hD']
  -- the slice curve `c r = inv (r • x₀)`
  have hz : r₀ • x₀ ∈ Φ D '' C.U := by rw [← hΦu]; exact ⟨u, hU, rfl⟩
  have hinvd : ContDiffAt ℝ ∞ C.inv (r₀ • x₀) := by
    have := C.inv_contDiffAt_int hU hd hW; rwa [hΦu] at this
  set c' := fderiv ℝ C.inv (r₀ • x₀) x₀
  have hline : HasDerivAt (fun r : ℝ => r • x₀) x₀ r₀ := by
    simpa using (hasDerivAt_id r₀).smul_const x₀
  have hc : HasDerivAt (fun r : ℝ => C.inv (r • x₀)) c' r₀ := by
    have h1 := (hinvd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt r₀ hline
    exact h1
  have hcr₀ : C.inv (r₀ • x₀) = u := hinv
  -- eventual facts along the slice
  have hzev : ∀ᶠ r in 𝓝 r₀, r • x₀ ∈ Φ D '' C.U :=
    hline.continuousAt.eventually (C.openImg.mem_nhds hz)
  have hpos : ∀ᶠ r in 𝓝 r₀, 0 < r := lt_mem_nhds hr₀
  have hPc : ContinuousAt (fun r : ℝ => P D (C.inv (r • x₀))) r₀ := by
    have hP := (P_contDiffAt_int hd hW).continuousAt
    rw [← hcr₀] at hP
    exact ContinuousAt.comp (g := P D) (f := fun r : ℝ => C.inv (r • x₀)) hP hc.continuousAt
  have hPne : ∀ᶠ r in 𝓝 r₀, planeNormSq (P D (C.inv (r • x₀))) ≠ 0 := by
    have h1 : planeNormSq (P D (C.inv (r₀ • x₀))) ≠ 0 := by
      rw [hcr₀, show planeNormSq (P D u) = 1 from hx₀]; norm_num
    exact (planeNormSq_contDiff.continuous.continuousAt.comp hPc).eventually
      (isOpen_ne.mem_nhds h1)
  -- (i) `DΦ(u) c' = x₀`
  have hΦd : HasFDerivAt (Φ D) (fderiv ℝ (Φ D) u) u :=
    (((C.good hU).1).differentiableAt (by norm_num)).hasFDerivAt
  have hΦc : fderiv ℝ (Φ D) u c' = x₀ := by
    have h1 : HasFDerivAt (Φ D) (fderiv ℝ (Φ D) u) (C.inv (r₀ • x₀)) := by rw [hcr₀]; exact hΦd
    have h2 := h1.comp_hasDerivAt r₀ hc
    have h3 : (Φ D ∘ fun r : ℝ => C.inv (r • x₀)) =ᶠ[𝓝 r₀] fun r => r • x₀ := by
      filter_upwards [hzev] with r hr
      exact (C.inv_spec hr).2
    exact h2.unique (hline.congr_of_eventuallyEq h3)
  -- (ii) `D(disk') c' ≠ 0`
  have hAc : A c' ≠ 0 := by
    have h1 : HasFDerivAt (fun v => S.Rq Z (Q D v)) A (C.inv (r₀ • x₀)) := by rw [hcr₀]; exact hA
    have h2 := nPL.hasFDerivAt.comp_hasDerivAt r₀ (h1.comp_hasDerivAt r₀ hc)
    have h3 : (fun r : ℝ => S.nmap Z x₀ (C.F (r • x₀))) =ᶠ[𝓝 r₀]
        (⇑nPL ∘ ((fun v => S.Rq Z (Q D v)) ∘ fun r : ℝ => C.inv (r • x₀))) := by
      filter_upwards [hzev, hpos, hPne] with r hr hr0 hr1
      simp only [Function.comp_apply, nPL_apply, CollarData.nP_Rq]
      rw [show pP (Q D (C.inv (r • x₀))) = P D (C.inv (r • x₀)) from rfl, S.nmap_nz Z hr1]
      have hPn : nz (P D (C.inv (r • x₀))) = x₀ := by
        have hz0 : planeNormSq (r • x₀) ≠ 0 := by
          rw [planeNormSq_smul, show planeNormSq x₀ = 1 from hx₀]; positivity
        have := (C.inv_polar hr hz0).2
        rw [show Pn D (C.inv (r • x₀)) = nz (P D (C.inv (r • x₀))) from rfl] at this
        rw [this, planeNormSq_smul, show planeNormSq x₀ = 1 from hx₀, mul_one,
          Real.sqrt_sq hr0.le, smul_smul, inv_mul_cancel₀ hr0.ne', one_smul]
      rw [hPn]; rfl
    have h4 := h2.congr_of_eventuallyEq h3
    have hne := S.slice_deriv_ne hx₀ hZ.σr hu' h4
    intro h0; apply hne; rw [h0, map_zero]
  have hGc : (B.comp A) c' ≠ 0 := by
    rw [ContinuousLinearMap.comp_apply]
    intro h0; exact hAc (hBinj (h0.trans (map_zero B).symm))
  -- (iii) the kernel
  obtain ⟨L, hL⟩ := pP_linear
  have hP : HasFDerivAt (P D) (L.comp A) u := by
    have := L.hasFDerivAt.comp u hA
    refine this.congr_of_eventuallyEq (Eventually.of_forall fun v => ?_)
    simp only [Function.comp_apply, ← hL, CollarData.pP_Rq]; rfl
  have hnz : HasFDerivAt nz (fderiv ℝ nz (P D u)) (P D u) :=
    ((nz_contDiffAt (by rw [show planeNormSq (P D u) = 1 from hx₀]; norm_num)).differentiableAt
      (by simp)).hasFDerivAt
  have hPn : HasFDerivAt (Pn D) ((fderiv ℝ nz (P D u)).comp (L.comp A)) u := hnz.comp u hP
  have hns : HasFDerivAt planeNormSq (fderiv ℝ planeNormSq u) u :=
    ((planeNormSq_contDiff.differentiable (by simp)) u).hasFDerivAt
  have hΦ2 : HasFDerivAt (Φ D) (planeNormSq u • (fderiv ℝ nz (P D u)).comp (L.comp A) +
      (fderiv ℝ planeNormSq u).smulRight (Pn D u)) u := hns.smul hPn
  have hΦeq := hΦd.unique hΦ2
  have hPnu : Pn D u = x₀ := nz_of_unit hx₀
  intro v w hvw
  -- reduce to the kernel
  suffices hker : ∀ v, (B.comp A) v = 0 → v = 0 by
    have := hker (v - w) (by rw [map_sub, hvw, sub_self])
    exact sub_eq_zero.1 this
  intro v hv
  rw [ContinuousLinearMap.comp_apply] at hv
  have hAv : A v = 0 := hBinj (hv.trans (map_zero B).symm)
  set a := fderiv ℝ planeNormSq u v
  have hΦv : fderiv ℝ (Φ D) u v = a • x₀ := by
    rw [hΦeq]
    simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.comp_apply, hAv, map_zero, smul_zero, zero_add,
      ContinuousLinearMap.smulRight_apply, hPnu]
    rfl
  have hva : v = a • c' := by
    apply (C.good hU).2
    rw [hΦv, map_smul, hΦc]
  have h0 : a • (B.comp A) c' = 0 := by
    rw [← map_smul, ← hva, ContinuousLinearMap.comp_apply, hAv, map_zero]
  rcases smul_eq_zero.1 h0 with ha | ha
  · rw [hva, ha, zero_smul]
  · exact absurd ha hGc

end RoundSetup

end

end Rounding

end

section
-- from Scratch/RD30.lean

/-!
# Collar rounding, part 30: scaled zones, uniform bounds, and the contact estimate near the knot

* `Zones.sc σr s`: thresholds `s/4 < s/2 < s` with reference level `σr`.
* `nmap_sc`: the normal map is homogeneous: `nmap_s(x, n) = √s · nmap_1(x, n/√s)`.
* `nmap1_bound`, `F_deriv_bound`: uniform derivative bounds on compact sets.
* `Λ`, `Λ_zero`, `char_est`: near the knot the contact form is positive on angular vectors with
  bounded normal part.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

/-- Scaled zones. -/
def Zones.sc (σr s : ℝ) (hs : 0 < s) : Zones where
  σr := σr
  σb := s / 4
  σ₁ := s / 2
  σ₂ := s
  h0 := by positivity
  h1 := by linarith
  h2 := by linarith

lemma cut_scale {a b σ s : ℝ} (hs : 0 < s) : cut (a * s) (b * s) σ = cut a b (σ / s) := by
  unfold cut
  congr 1
  rw [show b * s - a * s = (b - a) * s by ring,
    show b * s - σ = (b - σ / s) * s by field_simp, mul_div_mul_right _ _ hs.ne']

namespace CollarData

variable (T : CollarData C)

/-- **Homogeneity of the normal map.** -/
lemma nmap_sc (σr : ℝ) {s : ℝ} (hs : 0 < s) (x n : Plane) :
    T.nmap (Zones.sc σr s hs) x n =
      Real.sqrt s • T.nmap (Zones.sc σr 1 one_pos) x ((Real.sqrt s)⁻¹ • n) := by
  set k := Real.sqrt s
  have hk : 0 < k := Real.sqrt_pos.2 hs
  have hσ : planeNormSq (k⁻¹ • n) = planeNormSq n / s := by
    rw [planeNormSq_smul, inv_pow, Real.sq_sqrt hs.le]; field_simp
  have hβ : cut (s / 2) s (planeNormSq n) = cut (1 / 2) 1 (planeNormSq (k⁻¹ • n)) := by
    rw [hσ, ← cut_scale hs]; congr 1 <;> ring
  have hχ : cut (s / 4 / 2) (s / 4) (planeNormSq n) =
      cut (1 / 4 / 2) (1 / 4) (planeNormSq (k⁻¹ • n)) := by
    rw [hσ, ← cut_scale hs]; congr 1 <;> ring
  have hcz : cz n = (k : ℂ) * cz (k⁻¹ • n) := by
    rw [cz_smul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hk.ne', Complex.ofReal_one,
      one_mul]
  have hM : T.rotM (Zones.sc σr s hs) x n = (k : ℂ) * T.rotM (Zones.sc σr 1 one_pos) x (k⁻¹ • n) := by
    simp only [rotM, Zones.sc]
    rw [hβ, hcz]; ring
  have hN : T.nmapC (Zones.sc σr s hs) x n =
      (k : ℂ) * T.nmapC (Zones.sc σr 1 one_pos) x (k⁻¹ • n) := by
    have e1 : T.nmapC (Zones.sc σr s hs) x n = T.rotM (Zones.sc σr s hs) x n -
        (cut (s / 4 / 2) (s / 4) (planeNormSq n) : ℂ) * (T.rotM (Zones.sc σr s hs) x n -
          ((T.rotM (Zones.sc σr s hs) x n * conj (T.τS σr x)).re : ℂ) * T.τS σr x) := rfl
    have e2 : T.nmapC (Zones.sc σr 1 one_pos) x (k⁻¹ • n) =
        T.rotM (Zones.sc σr 1 one_pos) x (k⁻¹ • n) -
        (cut (1 / 4 / 2) (1 / 4) (planeNormSq (k⁻¹ • n)) : ℂ) *
          (T.rotM (Zones.sc σr 1 one_pos) x (k⁻¹ • n) -
          ((T.rotM (Zones.sc σr 1 one_pos) x (k⁻¹ • n) * conj (T.τS σr x)).re : ℂ) * T.τS σr x) :=
      rfl
    rw [e1, e2, hM, hχ]
    have hre : ((k : ℂ) * T.rotM (Zones.sc σr 1 one_pos) x (k⁻¹ • n) * conj (T.τS σr x)).re =
        k * (T.rotM (Zones.sc σr 1 one_pos) x (k⁻¹ • n) * conj (T.τS σr x)).re := by
      rw [mul_assoc, Complex.re_ofReal_mul]
    rw [hre]; push_cast; ring
  simp only [nmap, hN]
  rw [show ((k : ℂ) * T.nmapC (Zones.sc σr 1 one_pos) x (k⁻¹ • n)) =
    k • T.nmapC (Zones.sc σr 1 one_pos) x (k⁻¹ • n) from (Complex.real_smul).symm, map_smul]

end CollarData

namespace RoundSetup

variable (S : RoundSetup C)

/-- `F` is smooth on the closed collar. -/
lemma F_contDiffAt_collar {x : Plane} (hx : x ∈ unitCircle) {r : ℝ} (hr : r ∈ Icc (1 - S.δ) 1) :
    ContDiffAt ℝ ∞ C.F (r • x) := by
  obtain ⟨hz, ht⟩ := S.tube x hx r hr
  obtain ⟨hd, -⟩ := collar_point C hx (by linarith [hr.1, S.hδ1]) hr.2 hz ht
  exact C.F_contDiffAt_int hz hd ht

end RoundSetup

/-! ### The contact form near the knot -/

lemma lam_add (y a b : Phase) :
    phaseRadialContact y (a + b) = phaseRadialContact y a + phaseRadialContact y b := by
  simp only [phaseRadialContact, phaseSymplecticForm, Pi.add_apply]; ring

lemma lam_smul (y a : Phase) (c : ℝ) :
    phaseRadialContact y (c • a) = c * phaseRadialContact y a := by
  simp only [phaseRadialContact, phaseSymplecticForm, Pi.smul_apply, smul_eq_mul]; ring

variable (D) in
/-- The contact form on an angular tube vector with normal part `ν`, at the parameter `(x, n)`. -/
def Λ (x n ν : Plane) : ℝ :=
  phaseRadialContact (Tm D.disk (mkq x n))
    (fderiv ℝ (Tm D.disk) (mkq x n) (mkq (circleTangent x) ν))

end

end Rounding

end

section
-- from Scratch/RD31.lean

/-!
# Collar rounding, part 31: the characteristic foliation of the rounded disk near the knot

For scaled zones `Z = Zones.sc σr s` with `s` small, every modified collar point has an angular
tangent vector on which the contact form is positive; hence the rounded disk has no
characteristic singularity in the collar.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

/-- `mkq` as a continuous linear map. -/
def mkqL : Plane × Plane →L[ℝ] Phase :=
  ⟨⟨⟨fun p => mkq p.1 p.2, fun a b => by ext i; fin_cases i <;> simp [mkq]⟩,
    fun c a => by ext i; fin_cases i <;> simp [mkq]⟩, by unfold mkq; fun_prop⟩

lemma diskChar_congr' {f g : Plane → Phase} {u : Plane} (h : f =ᶠ[𝓝 u] g) :
    diskCharacteristic f u = diskCharacteristic g u := by
  simp [diskCharacteristic, h.eq_of_nhds, h.fderiv_eq]

/-- A tangent vector with nonzero contact value forbids a characteristic singularity. -/
lemma diskChar_ne_of {f : Plane → Phase} {u v : Plane}
    (hv : phaseRadialContact (f u) (fderiv ℝ f u v) ≠ 0) : diskCharacteristic f u ≠ 0 := by
  intro h0
  have h1 : phaseRadialContact (f u) (fderiv ℝ f u (planeCoordinateVector 1)) = 0 := by
    have := congrFun h0 0; simpa [diskCharacteristic] using this
  have h2 : phaseRadialContact (f u) (fderiv ℝ f u (planeCoordinateVector 0)) = 0 := by
    have := congrFun h0 1; simpa [diskCharacteristic] using this
  have hv' : v = v 0 • planeCoordinateVector 0 + v 1 • planeCoordinateVector 1 := by
    ext i; fin_cases i <;> simp [planeCoordinateVector]
  apply hv
  rw [hv', map_add, map_smul, map_smul, lam_add, lam_smul, lam_smul, h1, h2]; ring

lemma circleTangent_mem {x : Plane} (hx : x ∈ unitCircle) : circleTangent x ∈ unitCircle := by
  have h : x 0 ^ 2 + x 1 ^ 2 = 1 := hx
  show planeNormSq (circleTangent x) = 1
  simp [planeNormSq, circleTangent]; linarith

namespace RoundSetup

variable (S : RoundSetup C)

/-- Data for the characteristic estimate. -/
structure CharData (S : RoundSetup C) (σr s : ℝ) where
  hs : 0 < s
  hs1 : s ≤ 1
  K₁ : ℝ
  MF : ℝ
  ε : ℝ
  hK₁0 : 0 ≤ K₁
  hMF0 : 0 ≤ MF
  hε : 0 < ε
  hK₁ : ∀ x ∈ unitCircle, ∀ m : Plane, ‖m‖ ≤ 1 →
    ‖fderiv ℝ (fun p : Plane × Plane => S.nmap (Zones.sc σr 1 one_pos) p.1 p.2) (x, m)‖ ≤ K₁
  hMF : ∀ x ∈ unitCircle, ∀ r ∈ Icc (1 - S.δ) 1, ‖fderiv ℝ C.F (r • x)‖ ≤ MF
  hΛ : ∀ x ∈ unitCircle, ∀ n ν : Plane, ‖n‖ < ε → ‖ν‖ ≤ K₁ * max 1 MF → 0 < Λ D x n ν
  hsε : s < ε ^ 2

variable {S} {σr s : ℝ}

/-- **Angular estimate at modified collar points.** -/
theorem angular_pos (hσr : σr ∈ Ioo 0 S.σmax) (cd : CharData S σr s)
    (hinner : s < (S.δ * S.m / 2) ^ 2)
    {u : Plane} (hu1 : 1 - S.δ < planeNormSq u) (hu : u ∈ closedUnitDisk)
    (hσ : planeNormSq (N D u) ≤ s) :
    ∃ v : Plane, 0 < phaseRadialContact (S.disk' (Zones.sc σr s cd.hs) u)
      (fderiv ℝ (S.disk' (Zones.sc σr s cd.hs)) u v) := by
  set Z := Zones.sc σr s cd.hs
  set Z1 := Zones.sc σr 1 one_pos
  have hu' : planeNormSq u ∈ Icc (1 - S.δ) 1 := ⟨hu1.le, hu⟩
  obtain ⟨hx₀, hΦu, hinv, hN, hd, hW, hU⟩ := S.polar hu'
  set r₀ := planeNormSq u
  set x₀ := P D u
  set t := circleTangent x₀
  have hr₀0 : 0 < r₀ := by linarith [S.hδ1]
  set y : ℝ → Plane := fun φ => Real.cos φ • x₀ + Real.sin φ • t
  have hy : ∀ φ, y φ ∈ unitCircle := fun φ => circle_curve hx₀ φ
  have hy0 : y 0 = x₀ := by simp [y]
  have hyd : HasDerivAt y t 0 := circle_curve_hasDerivAt x₀
  -- the angular curve in the disk
  set c : ℝ → Plane := fun φ => C.inv (r₀ • y φ)
  have hc0 : c 0 = u := by simp only [c, hy0]; exact hinv
  have hinvd : ContDiffAt ℝ ∞ C.inv (r₀ • x₀) := by
    have := C.inv_contDiffAt_int hU hd hW; rwa [hΦu] at this
  have hline : HasDerivAt (fun φ => r₀ • y φ) (r₀ • t) 0 := hyd.const_smul r₀
  have hcd : HasDerivAt c (fderiv ℝ C.inv (r₀ • x₀) (r₀ • t)) 0 := by
    have h1 : HasFDerivAt C.inv (fderiv ℝ C.inv (r₀ • x₀)) (r₀ • y 0) := by
      rw [hy0]; exact (hinvd.differentiableAt (by simp)).hasFDerivAt
    exact h1.comp_hasDerivAt 0 hline
  -- the rounded disk along the curve
  set k := Real.sqrt s
  have hk : 0 < k := Real.sqrt_pos.2 cd.hs
  have hk1 : k ≤ 1 := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt cd.hs1
  set N₁ : Plane × Plane → Plane := fun p => S.nmap Z1 p.1 p.2
  set g : ℝ → Plane × Plane := fun φ => (y φ, k⁻¹ • C.F (r₀ • y φ))
  set H : ℝ → Phase := fun φ => Tm D.disk (mkq (y φ) (k • N₁ (g φ)))
  have hcurve : ∀ φ, S.disk' Z (c φ) = H φ := by
    intro φ
    obtain ⟨hz, ht⟩ := S.tube (y φ) (hy φ) r₀ hu'
    obtain ⟨hdφ, hPφ⟩ := collar_point C (hy φ) hr₀0 hu hz ht
    have hpn : planeNormSq (c φ) = r₀ := by
      have hz0 : planeNormSq (r₀ • y φ) ≠ 0 := by
        rw [planeNormSq_smul, show planeNormSq (y φ) = 1 from hy φ]; positivity
      rw [(C.inv_polar hz hz0).1, planeNormSq_smul, show planeNormSq (y φ) = 1 from hy φ, mul_one,
        Real.sqrt_sq hr₀0.le]
    rw [S.disk'_of_collar (by rw [hpn]; exact hu1)]
    simp only [H, N₁, g]
    congr 1
    rw [← mkq_eta (S.Rq Z (Q D (c φ))), CollarData.pP_Rq, CollarData.nP_Rq]
    show mkq (P D (c φ)) (S.nmap Z (P D (c φ)) (N D (c φ))) = _
    rw [hPφ, S.nmap_sc σr cd.hs]
    rfl
  -- derivative of the curve on the right
  set m₀ := k⁻¹ • C.F (r₀ • x₀)
  have hF : HasFDerivAt C.F (fderiv ℝ C.F (r₀ • x₀)) (r₀ • y 0) := by
    rw [hy0]; exact ((S.F_contDiffAt_collar hx₀ hu').differentiableAt (by simp)).hasFDerivAt
  set w := fderiv ℝ C.F (r₀ • x₀) (r₀ • t)
  have hgd : HasDerivAt g (t, k⁻¹ • w) 0 :=
    hyd.prodMk ((hF.comp_hasDerivAt 0 hline).const_smul k⁻¹)
  have hg0 : g 0 = (x₀, m₀) := by simp only [g, hy0]; rfl
  have hN₁ : HasFDerivAt N₁ (fderiv ℝ N₁ (g 0)) (g 0) := by
    rw [hg0]
    exact ((S.nmap_contDiffAt (Z := Z1) hσr (n₀ := m₀) hx₀).differentiableAt (by simp)).hasFDerivAt
  set ν := k • fderiv ℝ N₁ (x₀, m₀) (t, k⁻¹ • w)
  have hNm : HasDerivAt (fun φ => k • N₁ (g φ)) ν 0 := by
    have := (hN₁.comp_hasDerivAt 0 hgd).const_smul k
    rw [hg0] at this; exact this
  have hmk : HasDerivAt (fun φ => mkq (y φ) (k • N₁ (g φ))) (mkq t ν) 0 := by
    have := mkqL.hasFDerivAt.comp_hasDerivAt 0 (hyd.prodMk hNm)
    exact this
  set n' := k • N₁ (x₀, m₀)
  have hq0 : mkq (y 0) (k • N₁ (g 0)) = mkq x₀ n' := by rw [hy0, hg0]
  have hTm : HasFDerivAt (Tm D.disk) (fderiv ℝ (Tm D.disk) (mkq x₀ n')) (mkq (y 0) (k • N₁ (g 0))) := by
    rw [hq0]
    have hne : planeNormSq (pP (mkq x₀ n')) ≠ 0 := by
      rw [pP_mkq, show planeNormSq x₀ = 1 from hx₀]; norm_num
    exact ((Tm_contDiffAt (tknot D) hne).differentiableAt (by simp)).hasFDerivAt
  have hH : HasDerivAt H (fderiv ℝ (Tm D.disk) (mkq x₀ n') (mkq t ν)) 0 := by
    have := hTm.comp_hasDerivAt 0 hmk
    exact this
  -- derivative of the curve on the left
  have hdisk := (S.disk'_smooth (Z := Z) hσr hinner hu).differentiableAt (by simp)
  have hL : HasDerivAt (S.disk' Z ∘ c) (fderiv ℝ (S.disk' Z) u
      (fderiv ℝ C.inv (r₀ • x₀) (r₀ • t))) 0 := by
    have h1 : HasFDerivAt (S.disk' Z) (fderiv ℝ (S.disk' Z) u) (c 0) := by
      rw [hc0]; exact hdisk.hasFDerivAt
    exact h1.comp_hasDerivAt 0 hcd
  have hfun : S.disk' Z ∘ c = H := funext hcurve
  rw [hfun] at hL
  have heq := hL.unique hH
  have hval : S.disk' Z u = Tm D.disk (mkq x₀ n') := by
    rw [← hc0, hcurve]; simp only [H]; rw [hq0]
  refine ⟨fderiv ℝ C.inv (r₀ • x₀) (r₀ • t), ?_⟩
  rw [heq, hval]
  -- bounds
  have hn'eq : n' = S.nmap Z x₀ (N D u) := by
    rw [hN, S.nmap_sc σr cd.hs]
  have hn' : ‖n'‖ < cd.ε := by
    have h1 : planeNormSq n' ≤ s := by
      rw [hn'eq, CollarData.planeNormSq_nmap]
      exact (CollarData.norm_nmapC_le (S.norm_τS hx₀ ⟨hσr.1, hσr.2.le⟩)).trans hσ
    have := sq_norm_le_planeNormSq n'
    have h2 := cd.hsε
    nlinarith [norm_nonneg n', cd.hε]
  have hm₀ : ‖m₀‖ ≤ 1 := by
    have h1 : planeNormSq m₀ ≤ 1 := by
      simp only [m₀]
      rw [planeNormSq_smul, inv_pow, Real.sq_sqrt cd.hs.le, ← hN]
      rw [inv_mul_le_iff₀ cd.hs, mul_one]; exact hσ
    have := sq_norm_le_planeNormSq m₀
    nlinarith [norm_nonneg m₀]
  have ht1 : ‖t‖ ≤ 1 := norm_le_one_of_circle (circleTangent_mem hx₀)
  have hw : ‖w‖ ≤ cd.MF := by
    have h1 := cd.hMF x₀ hx₀ r₀ hu'
    have h2 : ‖r₀ • t‖ ≤ 1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hr₀0]
      calc r₀ * ‖t‖ ≤ 1 * 1 := mul_le_mul hu'.2 ht1 (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    calc ‖w‖ ≤ ‖fderiv ℝ C.F (r₀ • x₀)‖ * ‖r₀ • t‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ cd.MF * 1 := mul_le_mul h1 h2 (norm_nonneg _) cd.hMF0
      _ = cd.MF := mul_one _
  have hν : ‖ν‖ ≤ cd.K₁ * max 1 cd.MF := by
    have h1 := cd.hK₁ x₀ hx₀ m₀ hm₀
    have h2 : ‖((t, k⁻¹ • w) : Plane × Plane)‖ ≤ max ‖t‖ (k⁻¹ * ‖w‖) := by
      rw [Prod.norm_def, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.2 hk)]
    have h3 : k * max ‖t‖ (k⁻¹ * ‖w‖) ≤ max 1 cd.MF := by
      rw [mul_max_of_nonneg _ _ hk.le, ← mul_assoc, mul_inv_cancel₀ hk.ne', one_mul]
      exact max_le_max (by nlinarith [norm_nonneg t]) hw
    calc ‖ν‖ = k * ‖fderiv ℝ N₁ (x₀, m₀) (t, k⁻¹ • w)‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hk]
      _ ≤ k * (cd.K₁ * ‖((t, k⁻¹ • w) : Plane × Plane)‖) := by
          gcongr
          exact (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right h1 (norm_nonneg _))
      _ ≤ k * (cd.K₁ * max ‖t‖ (k⁻¹ * ‖w‖)) := by gcongr; exact cd.hK₁0
      _ = cd.K₁ * (k * max ‖t‖ (k⁻¹ * ‖w‖)) := by ring
      _ ≤ cd.K₁ * max 1 cd.MF := by gcongr; exact cd.hK₁0
  exact cd.hΛ x₀ hx₀ n' ν hn' hν

end RoundSetup

end

end Rounding

end

section
-- from Scratch/RD32.lean

/-!
# Collar rounding, part 32: the rounded disk is a positive elliptic rational disk

* `Params`: reference level, scale, characteristic data and zone conditions.
* `disk'_char_zero`, `disk'_elliptic`.
* `rounded`: the rounded disk as a `PositiveEllipticRationalDisk K`.
* `Params.exists'`: admissible parameters exist.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

namespace RoundSetup

/-- Admissible rounding parameters. -/
structure Params (S : RoundSetup C) where
  σr : ℝ
  s : ℝ
  hσr : σr ∈ Ioo 0 S.σmax
  cd : CharData S σr s
  ok : ZoneOK S (Zones.sc σr s cd.hs)

variable {S : RoundSetup C}

/-- The zones of admissible parameters. -/
def Params.Z (p : Params S) : Zones := Zones.sc p.σr p.s p.cd.hs

lemma eq_D_near (p : Params S) {u : Plane} (hu : planeNormSq u < 1 - S.δ / 2) :
    S.disk' p.Z =ᶠ[𝓝 u] D.disk := by
  filter_upwards [planeNormSq_contDiff.continuous.continuousAt.eventually (gt_mem_nhds hu)]
    with v hv
  exact S.disk'_eq_inner p.ok.inner hv

/-- **No characteristic singularities except the centre.** -/
theorem disk'_char_zero (p : Params S) {u : Plane} (hu : u ∈ openUnitDisk) :
    diskCharacteristic (S.disk' p.Z) u = 0 ↔ u = 0 := by
  have hu' : u ∈ closedUnitDisk := by
    have : planeNormSq u < 1 := hu
    show planeNormSq u ≤ 1; linarith
  rcases lt_or_ge (planeNormSq u) (1 - S.δ / 2) with hin | hout
  · rw [diskChar_congr' (S.eq_D_near p hin)]; exact D.characteristic_zero u hu
  have hu1 : 1 - S.δ < planeNormSq u := by linarith [S.hδ]
  have hcollar : planeNormSq u ∈ Icc (1 - S.δ) 1 := ⟨hu1.le, hu'⟩
  have hne : u ≠ 0 := by
    intro h; rw [h] at hout; simp [planeNormSq] at hout; linarith [S.hδ1]
  have hDne : diskCharacteristic D.disk u ≠ 0 := fun h => hne ((D.characteristic_zero u hu).1 h)
  refine ⟨fun h => absurd h ?_, fun h => absurd h hne⟩
  rcases le_or_gt (planeNormSq (N D u)) p.s with hσ | hσ
  · obtain ⟨v, hv⟩ := S.angular_pos p.hσr p.cd p.ok.inner hu1 hu' hσ
    exact diskChar_ne_of hv.ne'
  · -- unmodified near `u`
    obtain ⟨-, -, -, -, -, hW, -⟩ := S.polar hcollar
    have hNc : ContinuousAt (N D) u := by
      have hQ := (Q_contDiffAt_int hu' hW).continuousAt
      exact nP_contDiff.continuous.continuousAt.comp hQ
    have hσc : ContinuousAt (fun v => planeNormSq (N D v)) u :=
      planeNormSq_contDiff.continuous.continuousAt.comp hNc
    have hcont := planeNormSq_contDiff.continuous.continuousAt (x := u)
    have hev : S.disk' p.Z =ᶠ[𝓝 u] D.disk := by
      filter_upwards [hσc.eventually (lt_mem_nhds hσ), hcont.eventually (lt_mem_nhds hu1),
        hcont.eventually (gt_mem_nhds (show planeNormSq u < 1 from hu))] with v hv1 hv2 hv3
      rw [S.disk'_of_collar hv2]
      exact S.disk'_unmod ⟨hv2.le, hv3.le⟩ hv1.le
    rw [diskChar_congr' hev]; exact hDne

/-- **Ellipticity at the centre.** -/
theorem disk'_elliptic (p : Params S) : ∃ κ : ℝ, 0 < κ ∧ ∀ v : Plane,
    fderiv ℝ (diskCharacteristic (S.disk' p.Z)) 0 v = κ • v := by
  have h0 : planeNormSq (0 : Plane) < 1 - S.δ / 2 := by
    simp [planeNormSq]; linarith [S.hδ1]
  have hev : diskCharacteristic (S.disk' p.Z) =ᶠ[𝓝 0] diskCharacteristic D.disk := by
    filter_upwards [planeNormSq_contDiff.continuous.continuousAt.eventually (gt_mem_nhds h0)]
      with w hw
    exact diskChar_congr' (S.eq_D_near p hw)
  rw [hev.fderiv_eq]; exact D.elliptic

/-- **The rounded disk.** -/
def rounded (p : Params S) : PositiveEllipticRationalDisk K where
  disk := S.disk' p.Z
  sphere _ hu := S.disk'_sphere hu
  smooth _ hu := S.disk'_smooth p.hσr p.ok.inner hu
  injective := S.disk'_injective p.ok
  immersion _ hu := S.disk'_immersion p.ok hu
  boundary := S.disk'_boundary
  antipodal_fibers _ hu _ hv := S.disk'_antipodal p.ok hu hv
  positive_boundary _ hu := S.disk'_positive_boundary p.hσr p.ok.inner hu
  characteristic_zero _ hu := S.disk'_char_zero p hu
  elliptic := S.disk'_elliptic p

end RoundSetup

end

end Rounding

end

section
-- from Scratch/RD33.lean

/-!
# Collar rounding, part 33: the straight ribbon

Near the knot the rounded disk is `u ↦ rib (P u) (ρf u)`, where
`rib x ρ = Tm(x, ρ • τ(x))` is smooth in `(x, ρ)`, odd (`rib (-x) (-ρ) = -rib x ρ`), and `ρf ≥ 0`.
Hence `D' ∪ -D'` is, near `K`, the image of the smooth equivariant ribbon `rib`.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric
open scoped ContDiff NNReal ComplexConjugate Real

namespace Rounding

noncomputable section

open BirkhoffGlobalSection.Rounding.CollarData (cz)

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D}

namespace CollarData

variable (T : CollarData C)

/-- The target direction as a plane vector. -/
def τP (σr : ℝ) (x : Plane) : Plane := DiskDyn.eC (T.τS σr x)

/-- The straight ribbon. -/
def rib (σr : ℝ) (x : Plane) (ρ : ℝ) : Phase := Tm D.disk (mkq x (ρ • T.τP σr x))

/-- The ribbon coordinate of a normal vector. -/
def ρc (σr : ℝ) (x n : Plane) : ℝ :=
  (Complex.exp (((T.ΓS σr x / 2 : ℝ) : ℂ) * Complex.I) * cz n * conj (T.τS σr x)).re

variable {T}

lemma rib_contDiffAt {σr : ℝ} (hσr : σr ∈ Ioo 0 T.σmax) {x₀ : Plane} (hx₀ : x₀ ∈ unitCircle)
    (ρ₀ : ℝ) : ContDiffAt ℝ ∞ (fun p : Plane × ℝ => T.rib σr p.1 p.2) (x₀, ρ₀) := by
  have hτ : ContDiffAt ℝ ∞ (fun p : Plane × ℝ => T.τP σr p.1) (x₀, ρ₀) :=
    DiskDyn.eC.contDiff.contDiffAt.comp _
      (ContDiffAt.comp (g := T.τS σr) (x₀, ρ₀) (T.τS_contDiffAt hσr hx₀) contDiffAt_fst)
  have hq : ContDiffAt ℝ ∞ (fun p : Plane × ℝ => mkq p.1 (p.2 • T.τP σr p.1)) (x₀, ρ₀) := by
    have : ContDiffAt ℝ ∞ (fun p : Plane × ℝ => ((p.1, p.2 • T.τP σr p.1) : Plane × Plane))
        (x₀, ρ₀) := contDiffAt_fst.prodMk (contDiffAt_snd.smul hτ)
    exact mkqL.contDiff.contDiffAt.comp _ this
  have hne : planeNormSq (pP (mkq x₀ (ρ₀ • T.τP σr x₀))) ≠ 0 := by
    rw [pP_mkq, show planeNormSq x₀ = 1 from hx₀]; norm_num
  exact ContDiffAt.comp (g := Tm D.disk) (f := fun p : Plane × ℝ => mkq p.1 (p.2 • T.τP σr p.1))
    (x₀, ρ₀) (Tm_contDiffAt (tknot D) hne) hq

lemma rib_zero {x : Plane} (hx : x ∈ unitCircle) (σr : ℝ) : T.rib σr x 0 = D.disk x := by
  rw [rib, zero_smul, mkq_zero, Tm_qOf (tknot D) hx]

end CollarData

namespace RoundSetup

variable {S : RoundSetup C}

end RoundSetup

end

end Rounding

end

section
-- from Scratch/TW3.lean

/-!
# Centre twist, part 3: the planar twist maps

* `CircleLift`: a smooth lift `T` of an orientation-preserving circle diffeomorphism
  (`T (θ + 2π) = T θ + 2π`, `T' ≥ m > 0`); `δ = T - id` is `2π`-periodic.
* `periodic_arg_contDiffAt`: periodic functions of the argument are smooth away from `0`.
* Unit-scale twist (profile length `L`): angular profile `sh = S · (1 - step)` (back to `0` after
  `L + 2`), `Ξ β = rot(sh(|β|) δ(arg β)) β`, `Hh β = -δ(arg β) · I(|β|)`.
-/

open BirkhoffGlobalSection Set Filter Topology MeasureTheory
open scoped ContDiff Real ComplexConjugate

namespace Twist

noncomputable section

open Rounding Rounding.CollarData

/-- A smooth lift of an orientation-preserving circle diffeomorphism. -/
structure CircleLift where
  T : ℝ → ℝ
  smooth : ContDiff ℝ ∞ T
  periodic : ∀ θ, T (θ + 2 * π) = T θ + 2 * π
  m : ℝ
  hm : 0 < m
  hm1 : m ≤ 1
  deriv_ge : ∀ θ, m ≤ deriv T θ

namespace CircleLift

variable (C : CircleLift)

end CircleLift

/-! ### Periodic functions of the argument -/

/-! ### Rotations -/

/-! ### The unit-scale twist -/

/-- The radius. -/
def rad (b : Plane) : ℝ := Real.sqrt (planeNormSq b)

lemma rad_contDiffAt {b : Plane} (hb : b ≠ 0) : ContDiffAt ℝ ∞ rad b := by
  have hne : planeNormSq b ≠ 0 := by
    intro h; apply hb
    have h0 : b 0 ^ 2 + b 1 ^ 2 = 0 := h
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (b 0), sq_nonneg (b 1)]
  exact SphereFlow.planeNormSq_contDiff.contDiffAt.sqrt hne

namespace CircleLift

variable (C : CircleLift)

end CircleLift

end

end Twist

end

section
-- from Scratch/LF3.lean

/-!
# Leaf structure, part F3: crossing an outward circle; orbit correspondence

* `OutCircle V R`: the field points outward along the circle `|z| = R`. Crossings of that circle
  are unique; the crossing time and point are smooth wherever a crossing exists; along transverse
  curves the crossing point has nonvanishing derivative.
* **`orbit_corr`**: if `DΩ(z)(V z) = h(z) • W(Ω z)` on a set containing a `V`-orbit segment, then
  `Ω` maps that segment onto a reparametrised `W`-orbit segment.
-/

open BirkhoffGlobalSection Set Filter Topology Planar
open scoped ContDiff NNReal Real

namespace Planar.LField

noncomputable section

/-- An outward circle for a planar field. -/
structure OutCircle (V : LField) where
  R : ℝ
  hR : 0 < R
  out : ∀ y : ℂ, ‖y‖ = R → 0 < ip (V.X y) y

variable {V : LField} (O : V.OutCircle)

namespace OutCircle

open Classical in
/-- The crossing time (`0` if there is none). -/
def time (w : ℂ) : ℝ := if h : ∃ t, ‖V.Fl t w‖ = O.R then h.choose else 0

/-- The crossing point. -/
def pt (w : ℂ) : ℂ := V.Fl (O.time w) w

end OutCircle

/-! ### Orbit correspondence -/

end

end Planar.LField

end

section
-- from Scratch/LF5.lean

/-!
# Leaf structure, part F5: the boundary parametrisation `Bd`

For a rounded disk, `Bd v = rib(v/|v|, a(1 - |v|))` is a genuinely smooth parametrisation (on
`v ≠ 0`) of the doubled surface `D' ∪ -D'` near the knot: `|v| < 1` gives `D'`, `|v| > 1` gives `-D'`.
It agrees with the knot on the unit circle, and its characteristic field points outward along the
unit circle, uniformly on a thin annulus.
-/

open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real

namespace Exit

noncomputable section

open Rounding Rounding.CollarData DiskDyn

/-- `ip (Yc f w) w` is the contact form on the angular vector. -/
lemma ip_Yc' (f : Plane → Phase) (w : ℂ) : ip (Yc f w) w =
    phaseRadialContact (f (eC w)) (fderiv ℝ f (eC w) (circleTangent (eC w))) := by
  rw [circleTangent_eq, map_add, map_smul, map_smul, ← SphereFlow.lamL_apply, map_add, map_smul,
    map_smul, SphereFlow.lamL_apply, SphereFlow.lamL_apply]
  simp only [ip, Yc, eC_symm_re, eC_symm_im, diskCharacteristic, eC_apply0, eC_apply1, smul_eq_mul]
  simp; ring

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}

/-- The boundary parametrisation. -/
def Bd (p : S.Params) (a : ℝ) (v : Plane) : Phase := S.rib p.σr (nz v) (a * (1 - Twist.rad v))

variable (p : S.Params) (a : ℝ)

lemma nz_ne_zero_iff {v : Plane} : planeNormSq v ≠ 0 ↔ v ≠ 0 := by
  constructor
  · intro h h0; apply h; rw [h0]; simp [planeNormSq]
  · intro hv h; apply hv
    have h0 : v 0 ^ 2 + v 1 ^ 2 = 0 := h
    ext i; fin_cases i <;> simp <;> nlinarith [sq_nonneg (v 0), sq_nonneg (v 1)]

lemma Bd_contDiffAt {v : Plane} (hv : v ≠ 0) : ContDiffAt ℝ ∞ (Bd p a) v := by
  have hn : planeNormSq v ≠ 0 := nz_ne_zero_iff.2 hv
  have hx := nz_mem hn
  have h1 := CollarData.rib_contDiffAt (T := S.toCollarData) p.hσr hx (a * (1 - Twist.rad v))
  have h2 : ContDiffAt ℝ ∞ (fun v : Plane => ((nz v, a * (1 - Twist.rad v)) : Plane × ℝ)) v :=
    (nz_contDiffAt hn).prodMk (contDiffAt_const.mul (contDiffAt_const.sub (Twist.rad_contDiffAt hv)))
  have h3 : ContDiffAt ℝ ∞ ((fun q : Plane × ℝ => S.rib p.σr q.1 q.2) ∘
      (fun v : Plane => ((nz v, a * (1 - Twist.rad v)) : Plane × ℝ))) v :=
    ContDiffAt.comp (g := fun q : Plane × ℝ => S.rib p.σr q.1 q.2)
      (f := fun v : Plane => ((nz v, a * (1 - Twist.rad v)) : Plane × ℝ)) v h1 h2
  exact h3

lemma rad_circle {x : Plane} (hx : x ∈ unitCircle) : Twist.rad x = 1 := by
  simp [Twist.rad, show planeNormSq x = 1 from hx]

lemma Bd_circle {x : Plane} (hx : x ∈ unitCircle) : Bd p a x = D.disk x := by
  rw [Bd, nz_circle hx, rad_circle hx, sub_self, mul_zero, CollarData.rib_zero hx]

/-- The characteristic field of `Bd` points outward along the unit circle. -/
lemma ip_Yc_Bd_pos {w : ℂ} (hw : ‖w‖ = 1) : 0 < ip (Yc (Bd p a) w) w := by
  have hx : eC w ∈ unitCircle := mem_unitCircle_eC.2 hw
  have hx0 : eC w ≠ 0 := fun h => by rw [h] at hx; simp [unitCircle, planeNormSq] at hx
  rw [ip_Yc']
  have he := RoundSetup.fderiv_tangent_eq hx ((Bd_contDiffAt p a hx0).differentiableAt (by simp))
    ((D.smooth _ (unitCircle_sub hx)).differentiableAt (by simp)) fun v hv => Bd_circle p a hv
  rw [he, Bd_circle p a hx]
  exact D.positive_boundary _ hx

lemma Yc_Bd_contDiffAt {w : ℂ} (hw : w ≠ 0) : ContDiffAt ℝ ∞ (Yc (Bd p a)) w :=
  Yc_contDiffAt (Bd_contDiffAt p a (by simpa using hw))

end

end Exit

end

section
-- from Scratch/LF6.lean

/-!
# Leaf structure, part F6: the boundary flow and its crossing of the knot

The characteristic field of `Bd`, cut off to a thin annulus around the unit circle, gives a smooth
compactly supported planar field. The unit circle is an outward circle for it, and every orbit
starting in the inner half of the annulus crosses the unit circle in forward time.
-/

open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real

namespace Exit

noncomputable section

open Rounding Rounding.CollarData DiskDyn

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}

/-- Data for the boundary flow. -/
structure BdData (p : S.Params) where
  a : ℝ
  ha : 0 < a
  η : ℝ
  c : ℝ
  hη : 0 < η
  hη2 : η < 1 / 2
  hc : 0 < c
  outw : ∀ w : ℂ, 1 - η ≤ ‖w‖ → ‖w‖ ≤ 1 + η → c ≤ ip (Yc (Bd p a) w) w

namespace BdData

variable {p : S.Params} (B : BdData p)

/-- Outer bump. -/
def b₁ : ContDiffBump (0 : ℂ) := ⟨1 + B.η, 1 + 2 * B.η, by linarith [B.hη], by linarith [B.hη]⟩
/-- Inner bump. -/
def b₂ : ContDiffBump (0 : ℂ) := ⟨1 - 2 * B.η, 1 - B.η, by linarith [B.hη2], by linarith [B.hη]⟩

/-- The annular cut-off. -/
def χ (w : ℂ) : ℝ := B.b₁ w * (1 - B.b₂ w)

/-- The cut-off boundary field. -/
def Y (w : ℂ) : ℂ := B.χ w • Yc (Bd p B.a) w

lemma χ_one {w : ℂ} (h1 : 1 - B.η ≤ ‖w‖) (h2 : ‖w‖ ≤ 1 + B.η) : B.χ w = 1 := by
  have e1 : B.b₁ w = 1 := B.b₁.one_of_mem_closedBall (by rw [mem_closedBall, dist_zero_right]; exact h2)
  have e2 : B.b₂ w = 0 := B.b₂.zero_of_le_dist (by rw [dist_zero_right]; exact h1)
  simp [χ, e1, e2]

lemma Y_eq {w : ℂ} (h1 : 1 - B.η ≤ ‖w‖) (h2 : ‖w‖ ≤ 1 + B.η) : B.Y w = Yc (Bd p B.a) w := by
  simp [Y, B.χ_one h1 h2]

lemma Y_contDiff : ContDiff ℝ ∞ B.Y := by
  rw [contDiff_iff_contDiffAt]; intro w
  rcases lt_or_ge ‖w‖ (1 - 2 * B.η) with h | h
  · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    have hb : B.b₂ =ᶠ[𝓝 w] 1 := B.b₂.eventuallyEq_one_of_mem_ball (by
      rw [mem_ball, dist_zero_right]; exact h)
    filter_upwards [hb] with y hy
    simp [Y, χ, hy]
  · have hw0 : w ≠ 0 := by
      rintro rfl; simp at h; linarith [B.hη2]
    have hb1 : ContDiffAt ℝ ∞ (fun w => (B.b₁ w : ℝ)) w := B.b₁.contDiff.contDiffAt
    have hb2 : ContDiffAt ℝ ∞ (fun w => (B.b₂ w : ℝ)) w := B.b₂.contDiff.contDiffAt
    exact (hb1.mul (contDiffAt_const.sub hb2)).smul (Yc_Bd_contDiffAt p B.a hw0)

lemma Y_supp : HasCompactSupport B.Y := by
  have h1 : HasCompactSupport B.χ := B.b₁.hasCompactSupport.mul_right
  exact h1.smul_right

/-- The boundary flow. -/
abbrev V : LField := LField.ofSmooth B.Y B.Y_contDiff B.Y_supp

lemma V_X (w : ℂ) : B.V.X w = B.Y w := rfl

/-- The unit circle is an outward circle of the boundary flow. -/
def OC : B.V.OutCircle where
  R := 1
  hR := one_pos
  out y hy := by
    rw [V_X, B.Y_eq (by rw [hy]; linarith [B.hη]) (by rw [hy]; linarith [B.hη])]
    exact ip_Yc_Bd_pos p B.a hy

end BdData

end

end Exit

end

section
-- from Scratch/LF7.lean

/-!
# Leaf structure, part F7: the change of chart `Ω` from the disk collar to the boundary annulus

On the open collar `Rg = {1 - δΩ < |u|² < 1}` of a rounded disk, `Ω u = (1 - ρc(u)/a) • P u`
satisfies `D' = Bd ∘ Ω`. `Ω` is smooth, injective, an immersion, maps into the annulus where the
boundary flow is defined, and transports the characteristic field:
`DΩ(char D') = det(DΩ) • char Bd ∘ Ω`.
-/

open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real ComplexConjugate

namespace Exit

noncomputable section

open Rounding Rounding.CollarData DiskDyn

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}

/-- The ribbon coordinate of a disk point. -/
def ρu (p : S.Params) (u : Plane) : ℝ := S.ρc p.σr (P D u) (N D u)

/-- The change of chart. -/
def Ω (p : S.Params) (a : ℝ) (u : Plane) : Plane := (1 - ρu p u / a) • P D u

variable (p : S.Params)

/-- Data of the collar region on which `Ω` is used. -/
structure ΩData (B : BdData p) where
  δΩ : ℝ
  hδΩ : 0 < δΩ
  hδΩS : δΩ ≤ S.δ
  zone : ∀ u : Plane, 1 - δΩ < planeNormSq u → planeNormSq u ≤ 1 →
    planeNormSq (N D u) ≤ p.s / 8 ∧ ρu p u < B.a * B.η

namespace ΩData

variable {p} {B : BdData p} (O : ΩData p B)

/-- The open collar. -/
def Rg : Set Plane := {u | 1 - O.δΩ < planeNormSq u ∧ planeNormSq u < 1}

end ΩData

end

end Exit

end

section
-- from Scratch/LF8.lean

/-!
# Leaf structure, part F8: the exit map onto the knot

For a rounded disk with a centre chart and no periodic characteristic orbits:
`e θ = (boundary-flow crossing of the unit circle)(Ω(E θ))`, where `E θ` is the exit point of the
leaf with centre angle `θ` on the circle of radius `ρ₁`. `e` is smooth, `2π`-periodic, lies on the
unit circle and has nonvanishing derivative.
-/

open BirkhoffGlobalSection Set Filter Topology Planar Metric SphereFlow
open scoped ContDiff NNReal Real ComplexConjugate

namespace DiskDyn

noncomputable section

variable {K : Set Phase}

end

end DiskDyn

namespace Exit

noncomputable section

open Rounding Rounding.CollarData DiskDyn

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}

/-- All choices needed for the exit map of a rounded disk. -/
structure ExitSetup (p : S.Params) where
  B : BdData p
  O : ΩData p B
  D₂ : PositiveEllipticRationalDisk K
  hD₂ : ∀ u ∈ O.Rg, D₂.disk u = (S.rounded p).disk u
  L : LeafData D₂
  hρ₁ : 1 - O.δΩ < L.sdf.ρ₁ ^ 2
  hsep : ∀ u v : Plane, planeNormSq u = L.sdf.ρ₁ ^ 2 → planeNormSq v = L.sdf.ρ₂ ^ 2 →
    ρu p v ≤ ρu p u
  hρ₂ : L.sdf.ρ₂ ^ 2 < 1
  c₁ : ℝ
  hc₁ : 0 < c₁
  hout : ∀ y : ℂ, L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ L.sdf.ρ₂ → c₁ ≤ ip (Yc D₂.disk y) y

variable {p : S.Params} (X : ExitSetup p)

namespace ExitSetup

/-- The change of chart in complex coordinates. -/
def Ωc (w : ℂ) : ℂ := eC.symm (Ω p X.B.a (eC w))

/-- **The exit map onto the knot.** -/
def e (θ : ℝ) : ℂ := X.B.OC.pt (X.Ωc (X.L.E θ))

end ExitSetup

end

end Exit

end

section
-- from Scratch/CJ2.lean

/-!
# Conjugacy, part 2: the reflection of the boundary annulus

`ιP v = ((2 - |v|)/|v|) • (-v)` reflects the annulus around the unit circle (`|ιP v| = 2 - |v|`)
and acts antipodally on directions; it is an involution, equal to `-id` on the unit circle, and the
boundary parametrisation is odd under it: `Bd (ιP v) = - Bd v`. Consequently `ιP` maps the
characteristic field of `Bd` to `detP (DιP)` times itself.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real

namespace Conj

noncomputable section

open DiskDyn Rounding Twist Exit

/-- The reflection of the annulus. -/
def ιP (v : Plane) : Plane := ((2 - rad v) / rad v) • (-v)

end

end Conj

end

section
-- from Scratch/CJ3.lean

/-!
# Conjugacy, part 3: the boundary flow under the reflection

In complex coordinates `ιc w = ((2 - |w|)/|w|) (-w)`. The reflection maps orbit segments of the
boundary flow in the annulus `1 - η ≤ |w| ≤ 1 + η` to reparametrised orbit segments (orbit
correspondence with factor `detP (DιP)`), hence every point of the annulus crosses the unit circle and
the crossing point (the *label*) satisfies `ℓ (ιc w) = - ℓ w`.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real

namespace Conj

noncomputable section

open DiskDyn Rounding Twist Exit

/-- The reflection in complex coordinates. -/
def ιc (w : ℂ) : ℂ := eC.symm (ιP (eC w))

namespace BdLab

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
  {p : S.Params} (B : BdData p)

end BdLab

end

end Conj

end

section
-- from Scratch/CJ4.lean

/-!
# Conjugacy, part 4: the band map

`H w = |w| · gi (ℓ w)` on the open boundary annulus (`gi` is the identity or complex conjugation,
undoing the orientation sign of the exit map). It preserves `|w|`, commutes with the reflection,
is injective (radius and label determine a point) and has invertible derivative (the label has
nonzero derivative across the leaves, the radius increases along them).
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real ComplexConjugate

namespace Conj

noncomputable section

open DiskDyn Rounding Twist Exit

/-! ### The orientation correction -/

/-- Identity for `s = 1`, conjugation otherwise. -/
def gi (s : ℝ) (z : ℂ) : ℂ := if s = 1 then z else conj z

/-! ### The band map -/

namespace BdLab

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
  {p : S.Params} (B : BdData p)

/-- The open boundary annulus. -/
def Ao : Set ℂ := {w | 1 - B.η < ‖w‖ ∧ ‖w‖ < 1 + B.η}

/-- The band map. -/
def H (s : ℝ) (w : ℂ) : ℂ := (‖w‖ : ℂ) * gi s (B.OC.pt w)

end BdLab

end

end Conj

end

section
-- from Scratch/CJ5.lean

/-!
# Conjugacy, part 5: the global leaf flow of a disk

`W = χ · Yc D` with `χ w = expNegInvGlue (1 - |w|²)`: a smooth compactly supported field on `ℂ`,
a positive multiple of the characteristic field on the open unit disk and zero outside it. Its
orbits starting in the open disk stay there, and orbits of nonzero points avoid the centre.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real

namespace Conj

noncomputable section

open DiskDyn Rounding

namespace GF

variable {K : Set Phase} (D : PositiveEllipticRationalDisk K)

/-- The flat cut-off. -/
def χ (w : ℂ) : ℝ := expNegInvGlue (1 - ‖w‖ ^ 2)

/-- The cut-off characteristic field. -/
def Wf (w : ℂ) : ℂ := χ w • Yc D.disk w

lemma χ_contDiff : ContDiff ℝ ∞ χ :=
  (expNegInvGlue.contDiff (n := ⊤)).comp (contDiff_const.sub (contDiff_norm_sq ℝ))

lemma χ_pos {w : ℂ} (hw : ‖w‖ < 1) : 0 < χ w :=
  expNegInvGlue.pos_of_pos (by nlinarith [norm_nonneg w])

lemma χ_zero {w : ℂ} (hw : 1 ≤ ‖w‖) : χ w = 0 :=
  expNegInvGlue.zero_of_nonpos (by nlinarith)

lemma Wf_zero {w : ℂ} (hw : 1 ≤ ‖w‖) : Wf D w = 0 := by simp [Wf, χ_zero hw]

lemma Wf_contDiff : ContDiff ℝ ∞ (Wf D) := by
  rw [contDiff_iff_contDiffAt]; intro w
  rcases le_or_gt ‖w‖ 1 with h | h
  · exact (χ_contDiff.contDiffAt).smul (Yc_contDiffAt (D.smooth _ (mem_closedUnitDisk_eC.2 h)))
  · refine contDiffAt_const (c := (0 : ℂ)).congr_of_eventuallyEq ?_
    filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds h] with y hy
    exact Wf_zero D (le_of_lt hy)

lemma Wf_supp : HasCompactSupport (Wf D) := by
  refine HasCompactSupport.intro (isCompact_closedBall (0 : ℂ) 1) fun w hw => ?_
  rw [mem_closedBall, dist_zero_right, not_le] at hw
  exact Wf_zero D hw.le

/-- **The global leaf flow.** -/
abbrev W : LField := LField.ofSmooth (Wf D) (Wf_contDiff D) (Wf_supp D)

lemma W_X (w : ℂ) : (W D).X w = χ w • Yc D.disk w := rfl

lemma ip_W {y : ℂ} (hy : ‖y‖ < 1) : ip ((W D).X y) y = χ y * ip (Yc D.disk y) y := by
  rw [W_X]; simp [ip, Complex.real_smul]; ring

end GF

end

end Conj

end

section
-- from Scratch/CJ6.lean

/-!
# Conjugacy, part 6: crossings of the global leaf flow

* `LField.reach_back`: in an outward annulus, backward orbits reach the inner circle.
* For an exit setup whose disk has an outward collar on `[ρ₁, 1]`, the circle of radius `ρ₁` is an
  outward circle of the global leaf flow `W`, and every point of the punctured open disk crosses it
  (forward from inside, via the leaf flow `V`; backward from outside).
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real

namespace Planar.LField

end Planar.LField

namespace Conj

noncomputable section

open DiskDyn Rounding Exit

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} (X : ExitSetup q)

/-- The collar hypothesis. -/
def Collar' : Prop := ∀ y : ℂ, X.L.sdf.ρ₁ ≤ ‖y‖ → ‖y‖ ≤ 1 → 0 < ip (Yc X.D₂.disk y) y

variable {X}

lemma ρ₁_lt_one : X.L.sdf.ρ₁ < 1 := lt_trans X.L.sdf.hρ₁₂ X.L.sdf.hρ₂

lemma ip_W_pos (hcol : Collar' X) {y : ℂ} (h1 : X.L.sdf.ρ₁ ≤ ‖y‖) (h2 : ‖y‖ < 1) :
    0 < ip ((GF.W X.D₂).X y) y := by
  rw [GF.ip_W X.D₂ h2]
  exact mul_pos (GF.χ_pos h2) (hcol y h1 h2.le)

/-- The circle of radius `ρ₁` is outward for the global leaf flow. -/
def OCW (hcol : Collar' X) : (GF.W X.D₂).OutCircle where
  R := X.L.sdf.ρ₁
  hR := X.L.sdf.hρ₁
  out y hy := ip_W_pos hcol hy.ge (by rw [hy]; exact ρ₁_lt_one)

end

end Conj

end

section
-- from Scratch/CJ7.lean

/-!
# Conjugacy, part 7: the leaf label

`lab w = ℓ (Ωc (p w))`, where `p w` is the crossing point of the `W`-orbit of `w` with the circle of
radius `ρ₁` and `ℓ` is the crossing point of the boundary flow with the unit circle. It is a smooth
first integral of `W` on the punctured open disk, `lab (st θ) = e θ`, and every orbit passes through a
leaf start point. With `Θ = gi s ∘ lab` (where `e θ = exp (s θ i)`), `Θ (st θ) = exp (θ i)` and equal
labels force equal orbits.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real

namespace Conj

noncomputable section

open DiskDyn Rounding Exit

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q}

/-- **The leaf label.** -/
def lab (hcol : Collar' X) (w : ℂ) : ℂ := X.B.OC.pt (X.Ωc ((OCW hcol).pt w))

/-- The corrected label. -/
def Θ (hcol : Collar' X) (s : ℝ) (w : ℂ) : ℂ := gi s (lab hcol w)

end

end Conj

end

section
-- from Scratch/CJ11.lean

/-!
# Conjugacy, part 11: constants for the height function

The height function will be glued from `½ log |ψ|²` (centre), `C₀ - c₀ τ` (middle, `τ` the crossing
time of the circle of radius `ρ₁`) and `½ log (1 - (ρu/a)²)` (collar). The gluing requires the middle
piece to lie above the centre piece on the centre transition zone and below the collar piece on the
collar transition zone; by compactness `τ` is bounded there, and a small slope `c₀` does it.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real

namespace Conj

noncomputable section

open DiskDyn Rounding Exit

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q}

/-- Constants of the height function. -/
structure LyapConst (hcol : Collar' X) where
  rA : ℝ
  hrA : 0 < rA
  hrAm : rA ≤ X.L.m / 2
  hrA2 : rA ≤ 1 / 2
  ρa : ℝ
  ρb : ℝ
  hρa : X.L.sdf.ρ₁ < ρa
  hab : ρa < ρb
  hρb : ρb < 1
  c₀ : ℝ
  hc₀ : 0 < c₀
  C₀ : ℝ
  ineqA : ∀ u : ℂ, u ≠ 0 → ‖u‖ ≤ X.L.r₁ → rA ^ 2 / 4 ≤ ‖X.L.cc.ψ u‖ ^ 2 →
    ‖X.L.cc.ψ u‖ ^ 2 ≤ rA ^ 2 → Real.log (‖X.L.cc.ψ u‖ ^ 2) / 2 ≤ C₀ - c₀ * (OCW hcol).time u
  ineqC : ∀ u : ℂ, ρa ^ 2 ≤ ‖u‖ ^ 2 → ‖u‖ ^ 2 ≤ ρb ^ 2 →
    C₀ - c₀ * (OCW hcol).time u ≤ Real.log (1 - (ρu q (eC u) / X.B.a) ^ 2) / 2

end

end Conj

end

section
-- from Scratch/CJ12.lean

/-!
# Conjugacy, part 12: the height function and its local formulas

`Fh = (1 - βC) (βA FA + (1 - βA) FB) + βC FC` with `FA = ½ log |ψ|²`, `FB = C₀ - c₀ τ`,
`FC = ½ log (1 - (ρu/a)²)`, `βA = cut(|ψ|²)` (inner ball only) and `βC = 1 - cut(|u|²)`.
Near any point of the punctured disk one of three if-free formulas holds.
Also: derivative facts for cut-offs and a pointwise gluing lemma.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real

namespace Conj

noncomputable section

open DiskDyn Rounding Exit

/-! ### Cut-offs and gluing -/

/-! ### The height function -/

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q} {hcol : Collar' X} (LC : LyapConst hcol)

namespace LyapConst

variable (X) in
/-- The squared chart radius. -/
def aψ (u : ℂ) : ℝ := ‖X.L.cc.ψ u‖ ^ 2

/-- The centre weight. -/
def βA (u : ℂ) : ℝ := if ‖u‖ < X.L.r₁ then cut (LC.rA ^ 2 / 4) (LC.rA ^ 2) (aψ X u) else 0

variable (X) in
/-- The centre height. -/
def FA (u : ℂ) : ℝ := Real.log (aψ X u) / 2

/-- The middle height. -/
def FB (u : ℂ) : ℝ := LC.C₀ - LC.c₀ * (OCW hcol).time u

/-- The collar weight. -/
def βC (u : ℂ) : ℝ := 1 - cut (LC.ρa ^ 2) (LC.ρb ^ 2) (‖u‖ ^ 2)

variable (X) in
/-- The collar height. -/
def FC (u : ℂ) : ℝ := Real.log (1 - (ρu q (eC u) / X.B.a) ^ 2) / 2

/-- **The height function.** -/
def Fh (u : ℂ) : ℝ :=
  (1 - LC.βC u) * (LC.βA u * FA X u + (1 - LC.βA u) * LC.FB u) + LC.βC u * FC X u

end LyapConst

end

end Conj

end

section
-- from Scratch/CJ15.lean

/-!
# Conjugacy, part 15: the hemisphere map `P = exp (Fh) · Θ`

`P` is smooth on the open unit disk, equals the centre chart `ψ` near `0`, and `|P| = exp Fh`.
The height function is strictly increasing along every orbit of the punctured disk.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real

namespace Conj

noncomputable section

open DiskDyn Rounding Exit

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}
  {q : RS.Params} {X : ExitSetup q} {hcol : Collar' X} (LC : LyapConst hcol)

namespace LyapConst

local notation "WW" => GF.W X.D₂

/-- **The hemisphere map.** -/
def P (s : ℝ) (u : ℂ) : ℂ := if u = 0 then 0 else (Real.exp (LC.Fh u) : ℂ) * Θ hcol s u

end LyapConst

end

end Conj

end

section
-- from Scratch/CJ19.lean

/-!
# Conjugacy, part 19: the inverse band map

The band map `H` is inverted on a uniform annulus `1 - ε < |z| < 1 + ε`: `G = H⁻¹` is smooth there,
preserves `|z|`, is the identity correction `gi` on the unit circle and commutes with the
reflection `ιc`.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real

namespace Conj

noncomputable section

open DiskDyn Rounding Exit

namespace BdLab

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {S : RoundSetup C}
  {p : S.Params} (B : BdData p)

/-- The annulus of width `ε`. -/
def Aε (ε : ℝ) : Set ℂ := {z | 1 - ε < ‖z‖ ∧ ‖z‖ < 1 + ε}

end BdLab

end

end Conj

end

section
-- from Scratch/CJ20.lean

/-!
# Conjugacy, part 20: the conjugacy data and the collar identity

`ConjData` bundles an exit setup with rotation exit map, the height constants, the hemisphere
diffeomorphism `Φ = P⁻¹`, the inverse band map `G` and a band width `εS` such that the band of
`S0` of half-width `εS` corresponds to the outer collar. In the outer collar the disk is
`Bd ∘ G ∘ ζ ∘ P`, where `ζ a = (1 - √(1 - |a|²)) a/|a|` is the band coordinate of the model.
-/

open BirkhoffGlobalSection Set Filter Topology SphereFlow Metric Planar
open scoped ContDiff Real

namespace Conj

noncomputable section

open DiskDyn Rounding Exit

variable {K : Set Phase} {D : PositiveEllipticRationalDisk K} {C : Collar D} {RS : RoundSetup C}

/-- **The conjugacy data.** -/
structure ConjData (q : RS.Params) where
  X : ExitSetup q
  hcol : Collar' X
  s : ℝ
  hs : s = 1 ∨ s = -1
  he : ∀ ϑ : ℝ, X.e ϑ = Complex.exp (s * ϑ * Complex.I)
  LC : LyapConst hcol
  Φ : ℂ → ℂ
  hΦP : ∀ u ∈ ball (0 : ℂ) 1, Φ (LC.P s u) = u
  hPΦ : ∀ a ∈ ball (0 : ℂ) 1, LC.P s (Φ a) = a
  hΦs : ∀ a ∈ ball (0 : ℂ) 1, ContDiffAt ℝ ∞ Φ a
  hΦb : ∀ a ∈ ball (0 : ℂ) 1, Φ a ∈ ball (0 : ℂ) 1
  ε : ℝ
  hε : 0 < ε
  hεη : ε ≤ X.B.η
  G : ℂ → ℂ
  hGH : ∀ w ∈ BdLab.Ao X.B, G (BdLab.H X.B s w) = w
  hG : ∀ z ∈ BdLab.Aε ε, G z ∈ BdLab.Ao X.B ∧ BdLab.H X.B s (G z) = z ∧ ContDiffAt ℝ ∞ G z ∧
    ‖G z‖ = ‖z‖ ∧ G (ιc z) = ιc (G z)
  εS : ℝ
  hεS : 0 < εS
  hεSε : εS < ε
  hεS1 : εS < 1 / 2
  hK : ∀ a : ℂ, Real.sqrt (1 - εS ^ 2) ≤ ‖a‖ → ‖a‖ < 1 → LC.ρb ≤ ‖Φ a‖

namespace ConjData

variable {q : RS.Params} (Q : ConjData q)

end ConjData

end

end Conj

end

end BirkhoffGlobalSection


