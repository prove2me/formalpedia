-- Prove2me | Definitions.hex_16.hex_81.Def_TargetingNoTransfers_UtilitySpace
-- name    : TargetingNoTransfers_UtilitySpace
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:57:22.618713+00:00
-- url     : https://prove2.me/theorems/1681ad8a-561a-5625-bae0-ae663a282086
-- title:
--   Utility-space objects of Section 11: (R), $\mathcal U$, $K$, $x_U$, problems (16) and (18), $R_i$, $B_i$ and dual certificates (Definition 11)
-- statement:
--   1. **(R)**: $\theta\succ_i\theta'$ implies $U(\theta')/\theta'_i\ge U(\theta)/\theta_i$ (all $i$, $\theta,\theta'\in\Gamma$).
--   2. $K=\{U\in C(\Gamma):U\ge0\text{ convex}\}$ and $\mathcal U=\{U\in K:U\text{ satisfies (R)}\}$ (17).
--   3. $x_U(\theta)=\nabla_HU(\theta)-\mathbf 1(\nabla_HU(\theta)\cdot\theta-U(\theta))$ (15).
--   4. $\Phi(U)=\int_\Gamma\lambda Ug\,d\theta$, $\Pi(U)=\int_\Gamma x_Ug\,d\theta$. **$U_{\mathrm{pure}}$ solves (16)** if $U_{\mathrm{pure}}\in\mathcal U$, $\Pi(U_{\mathrm{pure}})\le s$, and $\Phi(U)\le\Phi(U_{\mathrm{pure}})$ for every $U\in\mathcal U$ with $\Pi(U)\le s$. **$U_{\mathrm{pure}}$ solves (18)** if it maximizes $\Phi(U)-c\cdot(\Pi(U)-s)$ over $\mathcal U$, $c=J^{-1}A$.
--   5. $R_i=\{(\theta,\theta')\in\Gamma\times\Gamma:\theta_k\theta'_i\ge\theta'_k\theta_i\ \forall k\ne i\}$ and $(B_iU)(\theta,\theta')=\theta_iU(\theta')-\theta'_iU(\theta)$.
--   6. **Dual certificate** (Definition 11): finite nonnegative Borel measures $\gamma_i\in M_+(R_i)$ with $\int_\Gamma\frac U{\theta^*}d\mu\le\sum_i\int_{R_i}B_iU\,d\gamma_i$ for every $U\in K$. It is **regionwise** if moreover $\operatorname{supp}\gamma_j\subseteq R_j\cap(\Gamma_j\times\Gamma_j)$ for every $j$.
--
--   **Formalization Note** $\nabla_HU$ is set to $0$ where it does not exist; for $U\in\mathcal U$ that is an $m$-null set (Corollary 3), so the integrals in (16) and (18) do not see it. Measures in $M_+(R_i)$ are finite Borel measures on $\mathbb R^N\times\mathbb R^N$ with $\gamma_i(R_i^c)=0$; the support condition is $\gamma_j((R_j\cap(\Gamma_j\times\Gamma_j))^c)=0$ (a closed set).
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, condition (R), (15)–(18), (22), Definition 11, pp. 32–36

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex
import Definitions.hex_02.hex_db.Def_TargetingNoTransfers_Primitives
import Definitions.hex_d4.hex_31.Def_TargetingNoTransfers_PureOption
import Definitions.hex_e4.hex_55.Def_TargetingNoTransfers_RentMeasure

open MeasureTheory

namespace TargetingNoTransfers

/-!
# Utility-space formulation (Section 11): `(R)`, `𝒰`, `K`, `x_U`, problems (16), (18), (22),
# `R_i`, `B_i` and dual certificates (Definition 11)

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7: condition (R) (p. 32), (15)
(p. 33), (16)–(17) (p. 33), (18) (p. 34), `K`, `R_i`, `B_i` (p. 35), (22) and Definition 11
(p. 36), and the regionwise certificates of Lemmas 3–4 (p. 36).

**Formalization Note.**
* Utility functions are `U : ℝ^N → ℝ`; only values on `Γ` matter. `C(Γ)` is `ContinuousOn U Γ`,
  convexity is `ConvexOn ℝ Γ U`.
* `xU U θ = ∇_H U(θ) − 𝟙(∇_H U(θ)·θ − U(θ))` (15), with `gradH` (`0` where the intrinsic
  gradient does not exist; for `U ∈ 𝒰` this is an `m`-null set by Corollary 3 and Rademacher, so
  the integrals in (16) and (18) do not see it).
* (16) and (18) are written with `∫_Γ λ U g dθ` and `∫_Γ x_U g dθ` (componentwise) against
  `m = volH N`; "`U_pure` solves" means `U_pure` is admissible (and feasible for (16)) and no
  admissible `U` does better.
* `R_i = {(θ, θ') ∈ Γ × Γ : θ_k θ'_i ≥ θ'_k θ_i ∀ k ≠ i}` and `(B_i U)(θ, θ') = θ_i U(θ') −
  θ'_i U(θ)`. `γ_i ∈ M_+(R_i)` is a finite Borel measure on `ℝ^N × ℝ^N` with `γ_i(R_iᶜ) = 0`.
* `supp(γ̄_j) ⊆ R_j ∩ (Γ_j × Γ_j)` (Lemma 3) is `γ̄_j((R_j ∩ (Γ_j × Γ_j))ᶜ) = 0`; the set is
  closed, so this is the support condition.
-/

/-- Condition (R): `θ ≻_i θ'` implies `U(θ')/θ'_i ≥ U(θ)/θ_i`. -/
def CondR {N : ℕ} (U : Pt N → ℝ) : Prop :=
  ∀ i, ∀ θ ∈ simplex N, ∀ θ' ∈ simplex N, closerTo i θ θ' → U θ / θ i ≤ U θ' / θ' i

/-- `U ∈ K`: continuous, nonnegative and convex on `Γ`. -/
def InK {N : ℕ} (U : Pt N → ℝ) : Prop :=
  ContinuousOn U (simplex N) ∧ (∀ θ ∈ simplex N, 0 ≤ U θ) ∧ ConvexOn ℝ (simplex N) U

/-- `U ∈ 𝒰` (17): `U ∈ K` and `U` satisfies (R). -/
def InUcal {N : ℕ} (U : Pt N → ℝ) : Prop := InK U ∧ CondR U

/-- (15): `x_U(θ) = ∇_H U(θ) − 𝟙 (∇_H U(θ) · θ − U(θ))`. -/
noncomputable def xU {N : ℕ} (U : Pt N → ℝ) (θ : Pt N) : Pt N :=
  gradH U θ - (dot (gradH U θ) θ - U θ) • ones N

/-- `Φ(U) = ∫_Γ λ U g dθ`. -/
noncomputable def welfareU {N : ℕ} (P : Primitives N) (U : Pt N → ℝ) : ℝ :=
  ∫ θ in simplex N, P.lam θ * U θ * P.g θ ∂(volH N)

/-- `Π(U) = ∫_Γ x_U g dθ`. -/
noncomputable def supplyU {N : ℕ} (P : Primitives N) (U : Pt N → ℝ) : Pt N :=
  mk (fun i => ∫ θ in simplex N, xU U θ i * P.g θ ∂(volH N))

/-- `U_pure` solves (16). -/
def Solves16 {N : ℕ} (P : Primitives N) (q : Pt N) : Prop :=
  InUcal (Upure q) ∧ (∀ i, supplyU P (Upure q) i ≤ P.s i) ∧
    ∀ U, InUcal U → (∀ i, supplyU P U i ≤ P.s i) → welfareU P U ≤ welfareU P (Upure q)

/-- The objective of (18): `∫_Γ λ U g dθ − c · (∫_Γ x_U g dθ − s)`, `c = J⁻¹A`. -/
noncomputable def lagrangian18 {N : ℕ} (P : Primitives N) (q : Pt N) (U : Pt N → ℝ) : ℝ :=
  welfareU P U - dot (costVec P q) (supplyU P U - P.s)

/-- `U_pure` solves (18). -/
def Solves18 {N : ℕ} (P : Primitives N) (q : Pt N) : Prop :=
  InUcal (Upure q) ∧ ∀ U, InUcal U → lagrangian18 P q U ≤ lagrangian18 P q (Upure q)

/-- `R_i = {(θ, θ') ∈ Γ × Γ : θ_k θ'_i ≥ θ'_k θ_i for every k ≠ i}`. -/
def Rset {N : ℕ} (i : Fin N) : Set (Pt N × Pt N) :=
  {p | p.1 ∈ simplex N ∧ p.2 ∈ simplex N ∧ ∀ k, k ≠ i → p.2 k * p.1 i ≤ p.1 k * p.2 i}

/-- `(B_i U)(θ, θ') = θ_i U(θ') − θ'_i U(θ)`. -/
def Bop {N : ℕ} (i : Fin N) (U : Pt N → ℝ) (p : Pt N × Pt N) : ℝ :=
  p.1 i * U p.2 - p.2 i * U p.1

/-- Definition 11: a dual certificate for `U_pure`. -/
def IsDualCertificate {N : ℕ} (P : Primitives N) (q : Pt N)
    (γ : Fin N → Measure (Pt N × Pt N)) : Prop :=
  (∀ i, IsFiniteMeasure (γ i) ∧ γ i (Rset i)ᶜ = 0) ∧
    ∀ U, InK U →
      sint (rentMeasure P q) (fun θ => U θ / thetaStar q θ) ≤
        ∑ i, ∫ p in Rset i, Bop i U p ∂(γ i)

/-- A regionwise dual certificate (Lemmas 3, 4): `supp γ_j ⊆ R_j ∩ (Γ_j × Γ_j)`. -/
def IsRegionwiseCertificate {N : ℕ} (P : Primitives N) (q : Pt N)
    (γ : Fin N → Measure (Pt N × Pt N)) : Prop :=
  IsDualCertificate P q γ ∧ ∀ j, γ j (Rset j ∩ (region q j ×ˢ region q j))ᶜ = 0

end TargetingNoTransfers


