-- Prove2me | Definitions.hex_f0.hex_0f.Def_BirkhoffGlobalSection_AdmissibleSphere
-- name    : BirkhoffGlobalSection_AdmissibleSphere
-- status  : Definition
-- author  : @arleee
-- created : 2026-12-07T06:52:11.366488+00:00
-- url     : https://prove2.me/theorems/f00f8a72-d1c2-5ba2-87dd-bcc227f33447
-- title:
--   Admissible spheres in the standard contact $S^3$
-- statement:
--   Definitions for a sphere-germ formulation of the classification of positive elliptic rational disks in the standard contact three-sphere $(S^3,\xi_0)$, where $\xi_0=\ker\lambda$ and
--   $$\lambda_y(v)=-\tfrac12\,(y_0v_2-y_2v_0+y_1v_3-y_3v_1)$$
--   is `phaseRadialContact`.
--
--   1. $S_0=S^3\cap\{y_3=0\}$ is the standard two-sphere, $K_0=S^3\cap\{y_1=y_3=0\}$ its equator, $\nu(y)=y/|y|$ the radial projection and $e_3=(0,0,0,1)$.
--   2. Sphere data $(f,N)$ (`SSurf`): $f$ is smooth along $S_0$, odd, injective on $S_0$ and maps $S_0$ into $S^3$; $N$ is smooth, even and $\langle f(x),N(x)\rangle=0$ on $S_0$. Its tubular map is
--   $$T_{f,N}(q)=|e(q)|\;\nu\!\big(f(\nu(e(q)))+q_3\,N(\nu(e(q)))\big),\qquad e(q)=(q_0,q_1,q_2,0).$$
--   3. The data are **admissible** if moreover $\det DT_{f,N}(x)>0$ for $x\in S_0$, and there is a smooth, even, positive function $h$ with
--   $$\lambda_x(w)=h(x)\,\lambda_{f(x)}(Df_x\,w)\quad(w\in T_xS_0),\qquad \lambda_x(e_3)=h(x)\,\lambda_{f(x)}(N(x)).$$
--   4. $K$ is a **conjugate sphere knot** (`ConjugateSphere K`) if $K=f(K_0)$ for admissible data $(f,N)$.
--   5. `NoPeriodic f`: the characteristic field of a disk $f$ (the field $(B,-A)$ when $f^*\lambda=A\,dx+B\,dy$) has no nonconstant periodic orbit in the punctured open unit disk.
--   6. `IsContactAt Φ y`: $\lambda_{\Phi(y)}(D\Phi_y v)=a\,\lambda_y(v)$ for all $v\perp y$, for some $a>0$; `SphereContacto`: a coorientation-preserving contactomorphism of $S^3$ with smooth inverse, not required to commute with $y\mapsto -y$.
--
--   Admissible data describe embedded, antipodally symmetric two-spheres whose contact germ agrees with that of $S_0$. Positive elliptic rational disks produce such spheres, and extending the germ to the whole sphere yields contactomorphisms carrying $K_0$ to the boundary knot.
--
--   **Formalization Note** Points of $S^3$ are vectors in `Phase` $=\mathbb R^4$; maps are ambient maps required to be smooth only at the relevant points. The names live in the sub-namespaces `SphereFlow`, `DiskDyn` and `TopLevel` of `BirkhoffGlobalSection`.
-- source:
--   Baker–Etnyre, Rational linking and contact geometry, https://etnyre.math.gatech.edu/preprints/papers/ratlink.pdf, Theorem 5.1 and its proof (pp. 10–13), p = 2; Giroux, Convexité en topologie de contact, Comment. Math. Helv. 66 (1991), Prop. II.1.2 (contact germs along surfaces)

import Definitions.hex_e9.hex_65.Def_BirkhoffGlobalSection_EllipticRationalDisk
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Admissible spheres in the standard contact three-sphere

The standard sphere `S0 = S³ ∩ {y₃ = 0}` carries the characteristic foliation of the standard contact
structure with two elliptic singular points `±(0,1,0,0)`. A sphere in `S³` is parametrized by a map
`f` on `S0` together with a transverse field `N` along it; it is *admissible* if `f` is an odd smooth
embedding into `S³`, its tubular map has positive Jacobian along `S0`, and the contact form pulls back
along `f` (and on `N`) to a positive multiple of the standard one. Such a sphere has the same
contact germ as `S0`.

Also: the standard circle `K₀ ⊂ S0`, the absence of periodic characteristic orbits on a disk, the
positive contact condition at a point, and (not necessarily equivariant) contactomorphisms of `S³`.
-/

namespace BirkhoffGlobalSection

open Set
open scoped ContDiff

namespace SphereFlow

noncomputable section

/-- Euclidean squared norm. -/
def nrm (y : Phase) : ℝ := phaseDot y y

/-- Radial projection to the unit sphere. -/
def ν (y : Phase) : Phase := (Real.sqrt (nrm y))⁻¹ • y

/-- The fourth coordinate vector, normal to `S0` along `S0`. -/
def dB : Phase := ![0, 0, 0, 1]

/-- The `4 × 4` determinant of four column vectors. -/
def det4 (a b c d : Phase) : ℝ :=
  a 0 * (b 1 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 1 * d 3 - c 3 * d 1) +
      b 3 * (c 1 * d 2 - c 2 * d 1)) -
    a 1 * (b 0 * (c 2 * d 3 - c 3 * d 2) - b 2 * (c 0 * d 3 - c 3 * d 0) +
      b 3 * (c 0 * d 2 - c 2 * d 0)) +
    a 2 * (b 0 * (c 1 * d 3 - c 3 * d 1) - b 1 * (c 0 * d 3 - c 3 * d 0) +
      b 3 * (c 0 * d 1 - c 1 * d 0)) -
    a 3 * (b 0 * (c 1 * d 2 - c 2 * d 1) - b 1 * (c 0 * d 2 - c 2 * d 0) +
      b 2 * (c 0 * d 1 - c 1 * d 0))

/-- The determinant of a linear map, computed on the standard basis. -/
def detL (M : Phase →L[ℝ] Phase) : ℝ :=
  det4 (M (Pi.single 0 1)) (M (Pi.single 1 1)) (M (Pi.single 2 1)) (M (Pi.single 3 1))

/-- The standard 2-sphere `S³ ∩ {y₃ = 0}`. -/
def S0 : Set Phase := {y | nrm y = 1 ∧ y 3 = 0}

/-- Projection to the hyperplane `y₃ = 0`. -/
def eP (q : Phase) : Phase := ![q 0, q 1, q 2, 0]

/-- Sphere data: `f` is an odd smooth embedding of `S0` into `S³`, and `N` is an even smooth field
along it, orthogonal to the position vector. -/
structure SSurf (f N : Phase → Phase) : Prop where
  smooth : ∀ x ∈ S0, ContDiffAt ℝ ∞ f x
  nsmooth : ∀ x ∈ S0, ContDiffAt ℝ ∞ N x
  sphere : ∀ x ∈ S0, f x ∈ unitThreeSphere
  inj : InjOn f S0
  perp : ∀ x ∈ S0, phaseDot (f x) (N x) = 0
  odd : ∀ x ∈ S0, f (-x) = -f x
  neven : ∀ x ∈ S0, N (-x) = N x

/-- The tubular map `TS f N q = |e q| · ν(f(ν(e q)) + q₃ N(ν(e q)))`, `e q = (q₀, q₁, q₂, 0)`. -/
def TS (f N : Phase → Phase) (q : Phase) : Phase :=
  Real.sqrt (nrm (eP q)) • ν (f (ν (eP q)) + q 3 • N (ν (eP q)))

end

end SphereFlow

namespace DiskDyn

/-- The characteristic field of the disk `f` has no nonconstant periodic orbit in the punctured
open unit disk. -/
def NoPeriodic (f : Plane → Phase) : Prop :=
  ∀ (γ : ℝ → Plane) (P : ℝ), 0 < P → (∀ t, γ (t + P) = γ t) → (∀ t, γ t ∈ openUnitDisk) →
    (∀ t, γ t ≠ 0) → (∀ t, HasDerivAt γ (diskCharacteristic f (γ t)) t) → False

end DiskDyn

namespace TopLevel

open SphereFlow

/-- The standard circle `{(a, 0, b, 0) : a² + b² = 1}`, the equator of `S0`. -/
def K₀ : Set Phase := {y | y ∈ unitThreeSphere ∧ y 1 = 0 ∧ y 3 = 0}

/-- The standard sphere data: the inclusion of `S0`. -/
def f₀ : Phase → Phase := id

/-- The standard transverse field along `S0`. -/
def N₀ : Phase → Phase := fun _ => dB

/-- Form-matching of a sphere `f` (with transverse field `N`) against the standard sphere: along
`S0` the contact form pulls back, on tangent vectors and on the transverse field, to a smooth, even,
positive multiple `h⁻¹` of the standard one. -/
def FormMatch (f N : Phase → Phase) : Prop :=
  ∃ h : Phase → ℝ, (∀ x ∈ S0, ContDiffAt ℝ ∞ h x) ∧ (∀ x ∈ S0, 0 < h x) ∧
    (∀ x ∈ S0, h (-x) = h x) ∧
    (∀ x ∈ S0, ∀ w, phaseDot x w = 0 → w 3 = 0 →
      phaseRadialContact (f₀ x) (fderiv ℝ f₀ x w) =
        h x * phaseRadialContact (f x) (fderiv ℝ f x w)) ∧
    (∀ x ∈ S0, phaseRadialContact (f₀ x) (N₀ x) = h x * phaseRadialContact (f x) (N x))

/-- Admissible sphere data. -/
structure Admissible (f N : Phase → Phase) : Prop where
  surf : SSurf f N
  det : ∀ x ∈ S0, 0 < detL (fderiv ℝ (TS f N) x)
  form : FormMatch f N

/-- `K` is the image of the standard circle on an admissible sphere. -/
def ConjugateSphere (K : Set Phase) : Prop :=
  ∃ f N : Phase → Phase, Admissible f N ∧ f '' K₀ = K

/-- Positive contact condition at `y`, on vectors tangent to `S³`. -/
def IsContactAt (Φ : Phase → Phase) (y : Phase) : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ v : Phase, phaseDot y v = 0 →
    phaseRadialContact (Φ y) (fderiv ℝ Φ y v) = a * phaseRadialContact y v

/-- A (not necessarily equivariant) coorientation-preserving contactomorphism of `S³`. Ambient
extensions are required to be smooth only at sphere points. -/
structure SphereContacto where
  toFun : Phase → Phase
  invFun : Phase → Phase
  smooth : ∀ y ∈ unitThreeSphere, ContDiffAt ℝ ∞ toFun y
  inv_smooth : ∀ y ∈ unitThreeSphere, ContDiffAt ℝ ∞ invFun y
  maps_sphere : MapsTo toFun unitThreeSphere unitThreeSphere
  inv_maps_sphere : MapsTo invFun unitThreeSphere unitThreeSphere
  left_inv : ∀ y ∈ unitThreeSphere, invFun (toFun y) = y
  right_inv : ∀ y ∈ unitThreeSphere, toFun (invFun y) = y
  contact : ∀ y ∈ unitThreeSphere, IsContactAt toFun y

end TopLevel

end BirkhoffGlobalSection


