-- Prove2me | Definitions.hex_b8.hex_d4.Def_NeutronDiffQ_BabuskaOsborn
-- name    : NeutronDiffQ_BabuskaOsborn
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:15:57.83259+00:00
-- url     : https://prove2.me/theorems/b8d45c8e-780e-5dfb-97fb-421ad0d493f1
-- title:
--   Babuska-Osborn conditions and $\varepsilon_h(\lambda)$ (Definitions 7-8, (62))
-- statement:
--   **Babuska-Osborn conditions** (Definition 7). The problem $A(\phi,\psi)=\lambda B(\phi,\psi)$ on $H^1_0(\Omega)$, discretized on the spaces $V^h_0$, satisfies them if
--
--   1. $A$ is bilinear and $|A(\phi,\psi)|\le C_A\|\phi\|_{H^1_0}\|\psi\|_{H^1_0}$ (52);
--   2. $\inf_{\|\phi\|=1}\sup_{\|\psi\|=1}|A(\phi,\psi)|\ge\alpha>0$ (53);
--   3. $\sup_\phi|A(\phi,\psi)|>0$ for every nonzero $\psi\in H^1_0$ (54);
--   4. $B$ is bilinear and $|B(\phi,\psi)|\le C_B\|\phi\|_{L^2}\|\psi\|_{H^1_0}$ (55);
--   5. there is $\beta:\mathbb R_{>0}\to\mathbb R_{>0}$ with $\inf_{\phi\in V^h_0,\|\phi\|=1}\sup_{\psi\in V^h_0,\|\psi\|=1}|A(\phi,\psi)|\ge\beta(h)$ for every $h$ (56);
--   6. $\sup_{\phi\in V^h_0}|A(\phi,\psi)|>0$ for every nonzero $\psi\in V^h_0$ (57);
--   7. $\lim_{h\to0}\beta(h)^{-1}\inf_{\chi\in V^h_0}\|\phi-\chi\|_{H^1_0}=0$ for every $\phi\in H^1_0$ (58).
--
--   **Approximation quantity** (Definition 8, (62)). With $\mathcal M(\lambda)=\{\phi\in H^1_0:\ a(\phi,\psi)=\lambda b(\phi,\psi)\ \forall\psi,\ \|\phi\|_{H^1}=1\}$,
--   $$\varepsilon_h(\lambda)=\sup_{\phi\in\mathcal M(\lambda)}\ \inf_{\psi\in V^h_0}\|\phi-\psi\|_{H^1}.$$
--
--   These are the hypotheses of the eigenvalue convergence theory of Babuska and Osborn used in Section V.
--
--   **Formalization Note** The spaces $V^h_0$ exist for $h=1/n$, so "for every $h>0$" and "$h\to0$" range over $h=1/n$, $n\ge1$. The inf-sup condition 2 is stated as: for every unit $\phi$, every $t<\alpha$ is exceeded by some $|A(\phi,\psi)|$ with $\|\psi\|=1$ (equivalent to the inf-sup bound and free of the real-supremum junk value). "Nonzero" means not a.e. zero. $\varepsilon_h$ and the infimum in condition 7 take values in $[0,\infty]$.
-- source:
--   Childs, Johnston, Kiedrowski, Vempati, Yu, Quantum Algorithms for Heterogeneous PDEs: The Neutron Diffusion Eigenvalue Problem, arXiv:2604.05098v2, Definition 7, pp. 15-16; Definition 8 and (62), p. 17

import Mathlib
import Definitions.hex_6b.hex_42.Def_NeutronDiffQ_FEM

open MeasureTheory Filter Topology
open scoped ENNReal

/-!
Section V of arXiv:2604.05098v2 (pp. 15-17): the Babuska-Osborn conditions (Definition 7) for a
pair of bilinear forms on `H¹₀(Ω)` with the finite element spaces `V^h_0`, and the approximation
quantity `ε_h(λ)` of (62) built on the normalized eigenspace of Definition 8.
-/

namespace NeutronDiffQ

/-- The `H¹` norm `‖f‖_{H¹(Ω)}` (5) as a real number (finite for `f ∈ H¹(Ω)`); the paper writes
`‖·‖_{H¹₀} := ‖·‖_{H¹}` (p. 8). -/
noncomputable def normH1 (f : E3 → ℝ) : ℝ :=
  (HunterPDE.Regularity.sobolevNorm 1 2 Omega f).toReal

/-- The `L²(Ω)` norm (4) as a real number. -/
noncomputable def normL2 (f : E3 → ℝ) : ℝ := (eLpNorm f 2 (volume.restrict Omega)).toReal

/-- `A` is a bilinear form on `H¹₀(Ω) × H¹₀(Ω)`: additive and homogeneous in each argument
(for arguments in `H¹₀(Ω)`). -/
def IsBilinearH10 (A : (E3 → ℝ) → (E3 → ℝ) → ℝ) : Prop :=
  ∀ f f' g : E3 → ℝ, H10 f → H10 f' → H10 g → ∀ c : ℝ,
    A (f + f') g = A f g + A f' g ∧ A (c • f) g = c * A f g ∧
    A g (f + f') = A g f + A g f' ∧ A g (c • f) = c * A g f

/-- **Definition 7** (pp. 15-16): the eigenvalue problem `A(ϕ,ψ) = λ B(ϕ,ψ)` on `H¹₀(Ω)` with the
finite element spaces `V^h_0` satisfies the **Babuska-Osborn conditions**:

1. `A` is bilinear and bounded, `|A(ϕ,ψ)| ≤ C_A ‖ϕ‖_{H¹₀} ‖ψ‖_{H¹₀}` (52);
2. inf-sup: `inf_{‖ϕ‖=1} sup_{‖ψ‖=1} |A(ϕ,ψ)| ≥ α > 0` (53) (for every unit `ϕ` the supremum is
   at least `α`, i.e. every `t < α` is exceeded by some `|A(ϕ,ψ)|`);
3. for every nonzero `ψ ∈ H¹₀`, `sup_ϕ |A(ϕ,ψ)| > 0` (54);
4. `B` is bilinear and `|B(ϕ,ψ)| ≤ C_B ‖ϕ‖_{L²} ‖ψ‖_{H¹₀}` (55);
5. a function `β : ℝ_{>0} → ℝ_{>0}` with the discrete inf-sup bound (56) on `V^h_0` for every `h`;
6. for every nonzero `ψ ∈ V^h_0`, `sup_{ϕ ∈ V^h_0} |A(ϕ,ψ)| > 0` (57);
7. `lim_{h→0} β(h)⁻¹ inf_{χ ∈ V^h_0} ‖ϕ − χ‖_{H¹₀} = 0` for every `ϕ ∈ H¹₀` (58).

"Nonzero" means not a.e. zero on `Ω`. The finite element spaces exist for `h = 1/n`, so "for
every `h > 0`" and "`h → 0`" range over `h = 1/n`, `n ≥ 1`, `n → ∞`. -/
def IsBabuskaOsborn (A B : (E3 → ℝ) → (E3 → ℝ) → ℝ) : Prop :=
  -- 1.
  IsBilinearH10 A ∧
  (∃ CA : ℝ, 0 < CA ∧ ∀ f g, H10 f → H10 g → |A f g| ≤ CA * normH1 f * normH1 g) ∧
  -- 2.
  (∃ α : ℝ, 0 < α ∧ ∀ f, H10 f → normH1 f = 1 →
    ∀ t < α, ∃ g, H10 g ∧ normH1 g = 1 ∧ t < |A f g|) ∧
  -- 3.
  (∀ g, H10 g → ¬ (g =ᵐ[volume.restrict Omega] 0) → ∃ f, H10 f ∧ 0 < |A f g|) ∧
  -- 4.
  IsBilinearH10 B ∧
  (∃ CB : ℝ, 0 < CB ∧ ∀ f g, H10 f → H10 g → |B f g| ≤ CB * normL2 f * normH1 g) ∧
  -- 5. - 7.
  ∃ β : ℝ → ℝ, (∀ h, 0 < h → 0 < β h) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ f ∈ FESpace n, normH1 f = 1 →
      ∀ t < β (1 / n), ∃ g ∈ FESpace n, normH1 g = 1 ∧ t < |A f g|) ∧
    (∀ n : ℕ, 1 ≤ n → ∀ g ∈ FESpace n, ¬ (g =ᵐ[volume.restrict Omega] 0) →
      ∃ f ∈ FESpace n, 0 < |A f g|) ∧
    (∀ f, H10 f → Tendsto (fun n : ℕ => (ENNReal.ofReal (β (1 / n)))⁻¹ *
        ⨅ χ ∈ FESpace n, HunterPDE.Regularity.sobolevNorm 1 2 Omega (f - χ)) atTop (𝓝 0))

/-- **Definition 8** (2.): the normalized eigenspace
`M(λ) = {ϕ ∈ H¹₀ : a(ϕ,ψ) = λ b(ϕ,ψ) ∀ψ ∈ H¹₀, ‖ϕ‖_{H¹} = 1}` of Problem 2. -/
def unitEigenspace (data : NeutronData) (lam : ℝ) : Set (E3 → ℝ) :=
  {f | H10 f ∧ (∀ g, H10 g → aForm data f g = lam * bForm data f g) ∧
    HunterPDE.Regularity.sobolevNorm 1 2 Omega f = 1}

/-- **(62)**: `ε_h(λ) = sup_{ϕ ∈ M(λ)} inf_{ψ ∈ V^h_0} ‖ϕ − ψ‖_{H¹}`, `h = 1/n`, in `[0, ∞]`. -/
noncomputable def epsH (data : NeutronData) (lam : ℝ) (n : ℕ) : ℝ≥0∞ :=
  ⨆ f ∈ unitEigenspace data lam, ⨅ g ∈ FESpace n,
    HunterPDE.Regularity.sobolevNorm 1 2 Omega (f - g)

end NeutronDiffQ


