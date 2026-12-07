-- Prove2me | Definitions.hex_c4.hex_24.Def_ClassicalSimQ_Eigenspace
-- name    : ClassicalSimQ_Eigenspace
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:19:24.245005+00:00
-- url     : https://prove2.me/theorems/c4243f38-8ffc-566b-be97-ba7fb768e652
-- title:
--   Fubini–Study Laplacian of $\mathbb{CP}^3$ and its eigenspaces $H_\ell$
-- statement:
--   Equip $X=\mathbb{CP}^3$ with the Fubini–Study metric $g_{[x]}(v,w)=\operatorname{Re}\langle v|w\rangle$ on $T_{[x]}X\cong x^\perp$, and let $\Delta$ be its nonpositive Laplace–Beltrami operator. For $\ell\in\mathbb N$,
--   $$
--   H_\ell=\{F:\ \Delta F=-4\ell(\ell+3)F\}.
--   $$
--   The spaces $H_\ell$ are finite-dimensional, mutually orthogonal, and $L^2(X,\sigma)=\widehat{\bigoplus}_\ell H_\ell$.
--
--   Concretely, a function $f$ on $\mathbb{CP}^n$ lifts to $F(z)=f([z])$ on $\mathbb C^{n+1}\setminus\{0\}\cong\mathbb R^{2n+2}$, and $(\Delta f)([u])$ is the Euclidean Laplacian of $F$ at any unit representative $u$. Because $F$ is invariant under complex scaling, this equals the Laplacian of the sphere $S^{2n+1}$, and the Hopf map $S^{2n+1}\to\mathbb{CP}^n$ is a Riemannian submersion with totally geodesic fibres for the metric $\operatorname{Re}\langle v|w\rangle$. As a check, harmonic polynomials of bidegree $(\ell,\ell)$ on $\mathbb C^4$ give eigenvalue $-2\ell(2\ell+6)=-4\ell(\ell+3)$.
--
--   The averaging operators $R_t$ act on each $H_\ell$ by a scalar (Proposition B.3).
--
--   **Formalization Note** `H ℓ` is the set of $f:\mathrm{Ray}\ 4\to\mathbb C$ whose lift is $C^2$ on $\mathbb C^4\setminus\{0\}$ and satisfies the eigenvalue equation at every unit vector. By elliptic regularity, the $L^2$ eigenfunctions are smooth, so this is the source's $H_\ell$.
-- source:
--   de Gois, Santos & Vieira, Quantum communication and Bell nonlocality require infinite classical communication to simulate, arXiv:2609.04182v1, App. B.5-B.5.1, pp. 20-22, Eqs. (100)-(104), (120)-(122)

import Mathlib
import Definitions.hex_b2.hex_60.Def_ClassicalSimQ_Ray

open Matrix

namespace ClassicalSimQ

/-!
# The Fubini–Study Laplacian of `ℂP^n` and the eigenspaces `H_ℓ` of `ℂP³` (Eqs. (100)–(104), (120)–(122))

de Gois, Santos and Vieira, arXiv:2609.04182v1, App. B.5 and B.5.1, pp. 20–22.

`X = ℂP³` carries the Fubini–Study metric `g_[x](v, w) = Re⟨v|w⟩` on `T_[x]X ≅ x^⊥` (Eq. (102)),
and `Δ` is its nonpositive Laplace–Beltrami operator (Eq. (104)). `H_ℓ` is the eigenspace
`Δ F = −4ℓ(ℓ+3) F` (Eq. (122)).

**Concrete Laplacian.** For `f` on `ℂP^n` let `F(z) = f([z])` on `ℂ^{n+1} ∖ {0} ≅ ℝ^{2n+2}`
(`liftRay`). Then `(Δ f)([u]) = (Δ_{ℝ^{2n+2}} F)(u)` for every unit vector `u`, where
`Δ_{ℝ^{2n+2}}` is the Euclidean Laplacian (sum of the second derivatives along the `2n+2` real
directions `e_j`, `i e_j`). This is the Laplace–Beltrami operator of the metric `Re⟨v|w⟩` on
`u^⊥`: `F` is invariant under `z ↦ c z` (`c ∈ ℂ ∖ {0}`), so its radial derivatives vanish and its
Euclidean Laplacian at a unit vector is the Laplacian of `S^{2n+1}`, and the Hopf map
`S^{2n+1} → ℂP^n` is a Riemannian submersion for this metric with totally geodesic fibres.
(Check: a harmonic polynomial of bidegree `(ℓ, ℓ)` on `ℂ⁴` restricts to an eigenfunction of
`S⁷` of degree `2ℓ`, eigenvalue `−2ℓ(2ℓ + 6) = −4ℓ(ℓ + 3)`, Eq. (122).)

`H ℓ` is the set of `f : ℂP³ → ℂ` whose lift is `C²` on `ℂ⁴ ∖ {0}` and which satisfy
`Δ f = −4ℓ(ℓ+3) f` at every point.

**Formalization Note.** The source's `H_ℓ ⊆ L²(X, σ)` consists of (classes of) smooth functions;
by elliptic regularity every `L²` eigenfunction of `Δ` is smooth, and conversely, so the `C²`
classical eigenfunctions are exactly the elements of `H_ℓ`.
-/

/-- The lift `F(z) = f([z])` of a function on `ℂP^n` to `ℂ^{n+1}` (at `z = 0` the junk ray). -/
noncomputable def liftRay {n : ℕ} (f : Ray (n + 1) → ℂ) (z : Fin (n + 1) → ℂ) : ℂ :=
  f (rayOf z)

/-- The Euclidean Laplacian of `F : ℂ^{n+1} → ℂ` at `u`, viewing `ℂ^{n+1}` as `ℝ^{2n+2}` with the
orthonormal basis `e_j, i e_j`. -/
noncomputable def eucLaplacian {n : ℕ} (F : (Fin (n + 1) → ℂ) → ℂ) (u : Fin (n + 1) → ℂ) : ℂ :=
  ∑ j : Fin (n + 1),
    (iteratedDeriv 2 (fun s : ℝ => F (u + ((s : ℂ)) • (Pi.single j 1 : Fin (n + 1) → ℂ))) 0 +
     iteratedDeriv 2 (fun s : ℝ => F (u + ((s : ℂ) * Complex.I) • (Pi.single j 1 : Fin (n + 1) → ℂ))) 0)

/-- The Fubini–Study Laplace–Beltrami operator of `ℂP^n` (metric `Re⟨v|w⟩` on `u^⊥`, Eq. (102)),
evaluated at the ray of a unit vector `u`. -/
noncomputable def fsLaplacian {n : ℕ} (f : Ray (n + 1) → ℂ) (u : Fin (n + 1) → ℂ) : ℂ :=
  eucLaplacian (liftRay f) u

/-- The eigenspace `H_ℓ = {F : Δ F = −4ℓ(ℓ+3) F}` of the Laplace–Beltrami operator of `ℂP³`
(Eqs. (120)–(122)). -/
def H (ℓ : ℕ) : Set (Ray 4 → ℂ) :=
  {f | ContDiffOn ℝ 2 (liftRay f) {z | z ≠ 0} ∧
    ∀ u : Fin 4 → ℂ, star u ⬝ᵥ u = 1 →
      fsLaplacian f u = -(4 * (ℓ : ℂ) * ((ℓ : ℂ) + 3)) * f (rayOf u)}

end ClassicalSimQ


