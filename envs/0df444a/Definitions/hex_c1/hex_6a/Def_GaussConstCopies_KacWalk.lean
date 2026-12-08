-- Prove2me | Definitions.hex_c1.hex_6a.Def_GaussConstCopies_KacWalk
-- name    : GaussConstCopies_KacWalk
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:52:55.070142+00:00
-- url     : https://prove2.me/theorems/c16ac68b-fad7-5dd5-9735-d43aa3b6fab7
-- title:
--   Strongly continuous unitary representations of $SO(3)$, $T_\pi=\tfrac13(\Pi_x+\Pi_y+\Pi_z)$ and the Kac walk on $S^2$
-- statement:
--   $SO(3)$ is the group of real orthogonal $3\times3$ matrices of determinant $1$, with the matrix topology; $e_x,e_y,e_z$ are the coordinate axis vectors.
--
--   - A **strongly continuous unitary representation** $\pi:SO(3)\to U(H)$ on a complex Hilbert space $H$ of any dimension is a group homomorphism into the bounded operators. Its values are unitary, and $g\mapsto\pi(g)v$ is continuous for every $v$.
--   - $\Pi_a$ is the orthogonal projection onto the subspace of vectors invariant under all rotations about the $a$-th axis, $\{v:\pi(g)v=v\ \text{whenever } ge_a=e_a\}$. The elements fixing $e_a$ are exactly the rotations about that axis. The paper's operator (Eq. (4.1)) is $T_\pi=\tfrac13(\Pi_x+\Pi_y+\Pi_z)$.
--   - **Kac walk on $S^2$.** $R_a(\theta)$ is the rotation of $\mathbb R^3$ by the angle $\theta$ about the $a$-th axis, and $\sigma$ is the surface measure of the unit sphere $S^2\subseteq\mathbb R^3$ (total mass $4\pi$). $L^2(S^2)$ is $L^2(\mathbb R^3,\sigma)$. The transition operator $K$ of the Kac walk chooses a coordinate axis uniformly at random and rotates by a uniformly random angle:
--   $$(Kf)(x)=\frac13\sum_{a}\frac1{2\pi}\int_0^{2\pi}f(R_a(\theta)x)\,d\theta\qquad\text{for $\sigma$-a.e. }x .$$
--   The formula determines the bounded operator $K$. It is the average of the unitary rotation operators, hence bounded, and it equals $T_\pi$ for the natural representation $(\pi(g)f)(x)=f(g^{-1}x)$ (p. 8).
-- source:
--   Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Section 4, Eq. (4.1), p. 8

import Definitions.hex_a4.hex_51.Def_GaussConstCopies_Hilbert

namespace GaussConstCopies

/-!
# Representations of SO(3), the operator `T_π`, and the Kac walk on `S²` (Section 4)

Briët, Castro-Silva, Walter, Witteveen, arXiv:2610.06794v2, Section 4, p. 8, Eq. (4.1).

* `SO3 = SO(3)`, the special orthogonal `3 × 3` real matrices (with the subspace topology of
  `Matrix (Fin 3) (Fin 3) ℝ`); `axis a` is the `a`-th coordinate unit vector (`a = 0, 1, 2` for the
  `x`-, `y`-, `z`-axis).
* `IsSO3Rep π`: `π : SO(3) → U(H)` is a strongly continuous unitary representation on a complex
  Hilbert space `H` (any dimension): a monoid homomorphism into the bounded operators whose values
  are unitary and with `g ↦ π(g) v` continuous for every `v`.
* `fixSub π a = {v : π(g) v = v for every g ∈ SO(3) with g e_a = e_a}`: the vectors invariant
  under all rotations about the `a`-th coordinate axis (the rotations about an axis are exactly
  the elements of SO(3) fixing the axis vector). It is a closed subspace.
* `Tpi π = T_π = (Π_x + Π_y + Π_z)/3` (Eq. (4.1)), `Π_a` the orthogonal projection onto
  `fixSub π a`.
* The Kac walk on `S²`. `rotAxis a θ` is the rotation by the angle `θ` about the `a`-th coordinate
  axis (acting on the two other coordinates in cyclic order). `sphereMeasure` is the surface
  measure of the unit sphere `S² ⊆ ℝ³` (Mathlib's `volume.toSphere`, which is `3 · vol(B³) = 4π` in
  total), pushed forward to `ℝ³`, so `L2S2 = L²(ℝ³, σ) = L²(S², σ)`. The transition operator of the
  Kac walk (choose a coordinate axis uniformly at random and rotate by a uniformly random angle,
  `ρ = 1/(2π)`) is
  `(K f)(x) = (1/3) ∑_a (1/2π) ∫₀^{2π} f(R_a(θ) x) dθ`;
  `IsKacOperator K` says that the bounded operator `K` on `L²(S²)` acts by this formula
  (almost everywhere). The formula determines `K` uniquely, and it defines a bounded operator
  (an average of the unitary rotation operators).
-/

/-- The rotation group `SO(3)`. -/
abbrev SO3 := Matrix.specialOrthogonalGroup (Fin 3) ℝ

/-- The `a`-th coordinate axis vector `e_a ∈ ℝ³`. -/
def axis (a : Fin 3) : Fin 3 → ℝ := Pi.single a 1

/-- A strongly continuous unitary representation of `SO(3)` on a complex Hilbert space `H`. -/
structure IsSO3Rep {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : SO3 →* (H →L[ℂ] H)) : Prop where
  unitary : ∀ g : SO3, π g ∈ unitary (H →L[ℂ] H)
  strongCont : ∀ v : H, Continuous fun g : SO3 => π g v

/-- The subspace of vectors invariant under every rotation about the `a`-th coordinate axis. -/
noncomputable def fixSub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    (π : SO3 →* (H →L[ℂ] H)) (a : Fin 3) : Submodule ℂ H :=
  ⨅ (g : SO3) (_ : (g : Matrix (Fin 3) (Fin 3) ℝ).mulVec (axis a) = axis a),
    LinearMap.ker ((π g - 1 : H →L[ℂ] H) : H →ₗ[ℂ] H)

/-- `T_π = (Π_x + Π_y + Π_z)/3`, `Π_a` the orthogonal projection onto `fixSub π a` (Eq. (4.1)). -/
noncomputable def Tpi {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (π : SO3 →* (H →L[ℂ] H)) : H →L[ℂ] H :=
  (1 / 3 : ℂ) • ∑ a : Fin 3, projOntoSet (fixSub π a : Set H)

/-- The rotation of `ℝ³` by the angle `θ` about the `a`-th coordinate axis:
`x_a ↦ x_a`, `x_{a+1} ↦ cos θ x_{a+1} − sin θ x_{a+2}`, `x_{a+2} ↦ sin θ x_{a+1} + cos θ x_{a+2}`
(indices mod 3). -/
noncomputable def rotAxis (a : Fin 3) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (fun i : Fin 3 =>
    if i = a then x a
    else if i = a + 1 then Real.cos θ * x (a + 1) - Real.sin θ * x (a + 2)
    else Real.sin θ * x (a + 1) + Real.cos θ * x (a + 2))

/-- The surface measure of the unit sphere `S² ⊆ ℝ³`, as a measure on `ℝ³`. -/
noncomputable def sphereMeasure : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3)) :=
  MeasureTheory.Measure.map Subtype.val
    (MeasureTheory.volume : MeasureTheory.Measure (EuclideanSpace ℝ (Fin 3))).toSphere

/-- `L²(S²)` with the surface measure. -/
noncomputable abbrev L2S2 := MeasureTheory.Lp ℂ 2 sphereMeasure

/-- `K` is the transition operator of the Kac walk on `S²`:
`(K f)(x) = (1/3) ∑_a (1/2π) ∫₀^{2π} f(R_a(θ) x) dθ` for almost every `x ∈ S²`. -/
def IsKacOperator (K : L2S2 →L[ℂ] L2S2) : Prop :=
  ∀ f : L2S2, (K f : EuclideanSpace ℝ (Fin 3) → ℂ) =ᵐ[sphereMeasure] fun x =>
    (1 / 3 : ℂ) * ∑ a : Fin 3,
      (1 / (2 * Real.pi) : ℂ) * ∫ θ in (0 : ℝ)..(2 * Real.pi), (f : _ → ℂ) (rotAxis a θ x)

end GaussConstCopies


