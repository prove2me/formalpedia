-- Prove2me | Definitions.hex_93.hex_7a.Def_TargetingNoTransfers_Groups
-- name    : TargetingNoTransfers_Groups
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T21:59:55.72269+00:00
-- url     : https://prove2.me/theorems/937ade90-3df6-5fc6-9526-c7bbfba68f3d
-- title:
--   Observable groups (Section 9): Assumption 2, Problem 2, the outer problem (12), $\eta_{ri}$, $v_{ri}$, CEUI (Definition 9) and genericity (Definition 10)
-- statement:
--   Groups $r=1,\dots,R$ have shares $\pi_r$, weights $\lambda_r$ and type densities $g_r$ ($G_r=g_r\cdot m|_\Gamma$); $s$ is the total supply.
--   * **Standing assumptions** (Section 9): $N\ge2$, $R\ge2$, $\pi_r>0$, $\sum_r\pi_r=1$, $s\gg0$, each $G_r$ a probability law, each $\lambda_r$ measurable with $0\le\lambda_r\le C$ on $\Gamma$, and **Assumption 2**: for every $r$ and nonempty $B$, the law of $\Theta_B$ has a density $g_{r,B}$ on the face $\Gamma_B$ (w.r.t. normalized $(|B|-1)$-dimensional Hausdorff measure), positive a.e., with $g_{r,B}$ and its weak gradient along $\Gamma_B$ in $L^2$; and $\lambda_{r,B}(\Theta_B)=E[\lambda_r(\Theta)\sum_{i\in B}\Theta_i\mid\Theta_B]$ has a measurable version, bounded on $\Gamma_B$ and positive a.e.
--   * **Problem 2**: maximize $\sum_r\pi_r\int\lambda_r\,\theta\cdot x_r\,dG_r$ (L-O) over rules $x_r$ satisfying (L-IC) within each group and (L-S) $\sum_r\pi_r\int x_r\,dG_r\le s$.
--   * $W_r(s_r)=\pi_rW(\lambda_r,g_r,s_r/\pi_r)$ (11); $(s_1,\dots,s_R)$ **solves (12)** if $s_r\in\mathbb R^N_+$, $\sum_rs_r\le s$ and $\sum_rW_r(s_r)$ is maximal.
--   * $\eta_{ri}=\int\lambda_r\theta_i\,dG_r$, $v_{ri}=\sup_{\theta\in\Gamma}\lambda_r(\theta)\theta_i$, and $\max_{l\ne r}$ over the other groups.
--   * **CEUI** (Definition 9): $p\in\mathbb R^N_{++}$, budgets $b_r\ge0$, rules $x_r$ with $\sum_r\pi_r\int x_r\,dG_r=s$ and $x_r(\theta)\in\arg\max_{z\in\mathbb R^N_+}\{\theta\cdot z:p\cdot z\le b_r\}$; group $r$ is active when $b_r>0$.
--   * **Genericity** (Definition 10): perturbations $((l_r,h_r)_r,\Delta s)$, $l_r\in C^1$, $h_r\in C^2$, at distance $\sum_r(\|l_r\|_{C^1}+\|h_r\|_{C^2})+\|\Delta s\|<\varepsilon$ from $0$ form $N_\varepsilon$; the perturbed primitives are $\lambda_r=e^{l_r}\lambda^*_r$, $g_r=e^{h_r}g^*_r/\int_\Gamma e^{h_r}g^*_r\,dm$, $s=s^*+\Delta s$. A property holds generically if for some $\varepsilon>0$ the perturbations in $N_\varepsilon$ with $s>0$ that induce admissible primitives with the property contain a subset of $N_\varepsilon$ that is open and dense in $N_\varepsilon$.
--
--   **Formalization Note** The product topology of footnote 8 is induced by the sum-of-norms distance above. "Admissible" is read as satisfying the Section 9 standing assumptions. Bounded $\lambda_r$ is the groupwise analogue of the baseline's bounded $\lambda$ and makes $v_{ri}$ finite.
-- source:
--   Tokarski, Targeting Without Transfers, arXiv:2602.00487v7, Section 9, Assumption 2, Problem 2, (11)–(12), Definitions 9–10, pp. 25–29

import Mathlib
import Definitions.hex_70.hex_1f.Def_TargetingNoTransfers_Simplex
import Definitions.hex_87.hex_63.Def_TargetingNoTransfers_Problem1
import Definitions.hex_0e.hex_82.Def_TargetingNoTransfers_Conditions

open MeasureTheory
open scoped ContDiff

namespace TargetingNoTransfers

/-!
# Observable groups (Section 9): Assumption 2, Problem 2, the outer problem (12), `η`, `v`,
# CEUI (Definition 9) and genericity (Definition 10)

Tokarski, *Targeting Without Transfers*, arXiv:2602.00487v7, Section 9 (pp. 25–29),
Assumption 2 (p. 25), Problem 2 (pp. 25–26), (11)–(12) (p. 26), Definition 9 (p. 28),
Definition 10 and footnote 8 (pp. 28–29).

**Formalization Note.**
* Groups are `Fin R`. Group `r` has share `π_r`, weight `λ_r` and type density `g_r` (w.r.t. `m`
  on `Γ`), `G_r = g_r · m|_Γ`; `s` is the total supply.
* Standing assumptions of Section 9 (`GroupPrimitives.Standing`): `N ≥ 2`, `R ≥ 2`, `π_r > 0`,
  `∑ π_r = 1`, `s ≫ 0` (the model's `s > 0`, read as in the baseline), each `G_r` a probability
  law (the type of a group-`r` agent "is distributed according to `G_r`", p. 25), each `λ_r : Γ → ℝ_+`
  measurable and bounded on `Γ` (the groupwise analogue of the baseline's bounded `λ`, which
  makes `v_ri` a finite supremum), and Assumption 2.
* Assumption 2: for every group `r` and nonempty `B ⊆ {1,…,N}`, the law of
  `Θ_B = (Θ_i)_{i∈B}/∑_{i∈B} Θ_i` (a point of the face `Γ_B`) has a density `g_{r,B}` w.r.t. the
  normalized `(|B| − 1)`-dimensional Hausdorff measure on `Γ_B`, positive a.e., with `g_{r,B}` and
  its first weak derivatives along `Γ_B` in `L²`; and `λ_{r,B}(Θ_B) = E[λ_r(Θ)∑_{i∈B}Θ_i ∣ Θ_B]`
  has a version that is measurable, bounded on `Γ_B` and positive a.e.
* `value1` is `W(λ, g, s)`; `W_r(s_r) = π_r W(λ_r, g_r, s_r/π_r)` (11); (12) maximizes
  `∑_r W_r(s_r)` over `s_r ∈ ℝ^N_+` with `∑_r s_r ≤ s`.
* `η_ri = ∫ λ_r θ_i dG_r`, `v_ri = sup_{θ∈Γ} λ_r(θ) θ_i` (the printed pointwise supremum),
  `max_{l≠r}` is `maxOther` (a finite supremum over `l ≠ r`, nonempty as `R ≥ 2`).
* CEUI (Definition 9): `p ∈ ℝ^N_{++}`, budgets `b_r ≥ 0`, allocation rules `x_r`, markets clear
  (`∑_r π_r ∫ x_r dG_r = s`) and `x_r(θ) ∈ argmax{θ·z : z ∈ ℝ^N_+, p·z ≤ b_r}` for all `θ ∈ Γ`,
  `r`. A group is active when `b_r > 0` (p. 65).
* Definition 10: perturbations `((l_r, h_r)_r, Δs)` with `l_r ∈ C¹`, `h_r ∈ C²` (represented as
  in Definition 7), the product topology of footnote 8 given by the distance
  `∑_r (‖l_r − l'_r‖_{C¹} + ‖h_r − h'_r‖_{C²}) + ‖Δs − Δs'‖`; the `ε`-neighbourhood `N_ε` is the set
  of perturbations at distance `< ε` from `0`. The property holds generically if, for some
  `ε > 0`, the perturbations in `N_ε` with `s = s* + Δs > 0` inducing admissible primitives
  (read: satisfying the standing assumptions) for which the property holds contain a subset of
  `N_ε` that is open in `N_ε` and dense in `N_ε`.
-/

/-- Primitives of the observable-group model. -/
structure GroupPrimitives (N R : ℕ) where
  /-- population shares `π_r` -/
  pi : Fin R → ℝ
  /-- weights `λ_r` -/
  lam : Fin R → Pt N → ℝ
  /-- type densities `g_r` (w.r.t. `m` on `Γ`) -/
  g : Fin R → Pt N → ℝ
  /-- total supply `s` -/
  s : Pt N

/-- The type law `G_r` of group `r`. -/
noncomputable def GroupPrimitives.G {N R : ℕ} (GP : GroupPrimitives N R) (r : Fin R) :
    Measure (Pt N) :=
  ((volH N).restrict (simplex N)).withDensity (fun θ => ENNReal.ofReal (GP.g r θ))

/-- `grad` is the weak gradient of `g` along the face `Γ_B`. -/
def IsWeakGradFace {N : ℕ} (B : Finset (Fin N)) (g : Pt N → ℝ) (grad : Pt N → Pt N) : Prop :=
  ∀ φ : Pt N → ℝ, ContDiff ℝ ∞ φ →
    (∃ K : Set (Pt N), IsCompact K ∧ K ⊆ faceInterior B ∧
      ∀ θ ∈ faceHull B, θ ∉ K → φ θ = 0) →
    ∀ v ∈ faceTangent B,
      ∫ θ in face B, g θ * fderiv ℝ φ θ v ∂(hausdorffNorm N (B.card - 1)) =
        -∫ θ in face B, dot (grad θ) v * φ θ ∂(hausdorffNorm N (B.card - 1))

/-- Assumption 2 (p. 25). -/
def Assumption2 {N R : ℕ} (GP : GroupPrimitives N R) : Prop :=
  ∀ r, ∀ B : Finset (Fin N), B.Nonempty →
    (∃ gB : Pt N → ℝ, ∃ gradB : Pt N → Pt N,
      (GP.G r).map (projFace B) =
          ((hausdorffNorm N (B.card - 1)).restrict (face B)).withDensity
            (fun θ => ENNReal.ofReal (gB θ)) ∧
        (∀ᵐ θ ∂((hausdorffNorm N (B.card - 1)).restrict (face B)), 0 < gB θ) ∧
        MemLp gB 2 ((hausdorffNorm N (B.card - 1)).restrict (face B)) ∧
        (∀ θ, gradB θ ∈ faceTangent B) ∧
        MemLp gradB 2 ((hausdorffNorm N (B.card - 1)).restrict (face B)) ∧
        IsWeakGradFace B gB gradB) ∧
    (∃ lamB : Pt N → ℝ, Measurable lamB ∧ (∃ C : ℝ, ∀ θ ∈ face B, |lamB θ| ≤ C) ∧
      (∀ᵐ θ ∂((GP.G r).map (projFace B)), 0 < lamB θ) ∧
      (fun θ => lamB (projFace B θ)) =ᵐ[GP.G r]
        (GP.G r)[fun θ => GP.lam r θ * ∑ i ∈ B, θ i |
          MeasurableSpace.comap (projFace B) inferInstance])

/-- Standing assumptions of Section 9. -/
def GroupPrimitives.Standing {N R : ℕ} (GP : GroupPrimitives N R) : Prop :=
  2 ≤ N ∧ 2 ≤ R ∧ (∀ r, 0 < GP.pi r) ∧ ∑ r, GP.pi r = 1 ∧ (∀ i, 0 < GP.s i) ∧
    (∀ r, IsProbabilityMeasure (GP.G r)) ∧
    (∀ r, Measurable (GP.lam r) ∧ (∀ θ ∈ simplex N, 0 ≤ GP.lam r θ) ∧
      ∃ C : ℝ, ∀ θ ∈ simplex N, GP.lam r θ ≤ C) ∧
    Assumption2 GP

/-- Feasibility in Problem 2: (L-IC) for every group and (L-S). -/
def IsFeasible2 {N R : ℕ} (GP : GroupPrimitives N R) (x : Fin R → Pt N → Pt N) : Prop :=
  (∀ r, IsAllocation (x r) ∧ IsIC (x r) ∧ ∀ i, Integrable (fun θ => x r θ i) (GP.G r)) ∧
    ∀ i, ∑ r, GP.pi r * ∫ θ, x r θ i ∂(GP.G r) ≤ GP.s i

/-- The objective (L-O). -/
noncomputable def objective2 {N R : ℕ} (GP : GroupPrimitives N R) (x : Fin R → Pt N → Pt N) :
    ℝ :=
  ∑ r, GP.pi r * ∫ θ, GP.lam r θ * dot θ (x r θ) ∂(GP.G r)

/-- `x` solves Problem 2. -/
def IsOptimal2 {N R : ℕ} (GP : GroupPrimitives N R) (x : Fin R → Pt N → Pt N) : Prop :=
  IsFeasible2 GP x ∧ ∀ x', IsFeasible2 GP x' → objective2 GP x' ≤ objective2 GP x

/-- (11): `W_r(s_r) = π_r W(λ_r, g_r, s_r/π_r)`. -/
noncomputable def groupValue {N R : ℕ} (GP : GroupPrimitives N R) (r : Fin R) (sr : Pt N) : ℝ :=
  GP.pi r * value1 (GP.G r) (GP.lam r) ((GP.pi r)⁻¹ • sr)

/-- `(s_1, …, s_R)` solves the outer problem (12). -/
def SolvesOuter {N R : ℕ} (GP : GroupPrimitives N R) (sr : Fin R → Pt N) : Prop :=
  (∀ r i, 0 ≤ sr r i) ∧ (∀ i, ∑ r, sr r i ≤ GP.s i) ∧
    ∀ sr' : Fin R → Pt N, (∀ r i, 0 ≤ sr' r i) → (∀ i, ∑ r, sr' r i ≤ GP.s i) →
      ∑ r, groupValue GP r (sr' r) ≤ ∑ r, groupValue GP r (sr r)

/-- `η_ri = ∫_Γ λ_r(θ) θ_i dG_r(θ)`. -/
noncomputable def etaGroup {N R : ℕ} (GP : GroupPrimitives N R) (r : Fin R) (i : Fin N) : ℝ :=
  ∫ θ, GP.lam r θ * θ i ∂(GP.G r)

/-- `v_ri = sup_{θ ∈ Γ} λ_r(θ) θ_i`. -/
noncomputable def vGroup {N R : ℕ} (GP : GroupPrimitives N R) (r : Fin R) (i : Fin N) : ℝ :=
  sSup ((fun θ => GP.lam r θ * θ i) '' simplex N)

/-- `max_{l ≠ r} f(l)`. -/
noncomputable def maxOther {R : ℕ} (f : Fin R → ℝ) (r : Fin R) : ℝ :=
  ⨆ l : {l : Fin R // l ≠ r}, f l.1

/-- Definition 9: a competitive equilibrium with unequal incomes `(p, b, x)`. -/
def IsCEUI {N R : ℕ} (GP : GroupPrimitives N R) (p : Pt N) (b : Fin R → ℝ)
    (x : Fin R → Pt N → Pt N) : Prop :=
  (∀ i, 0 < p i) ∧ (∀ r, 0 ≤ b r) ∧
    (∀ r, IsAllocation (x r) ∧ ∀ i, Integrable (fun θ => x r θ i) (GP.G r)) ∧
    (∀ i, ∑ r, GP.pi r * ∫ θ, x r θ i ∂(GP.G r) = GP.s i) ∧
    ∀ r, ∀ θ ∈ simplex N, dot p (x r θ) ≤ b r ∧
      ∀ z : Pt N, (∀ i, 0 ≤ z i) → dot p z ≤ b r → dot θ z ≤ dot θ (x r θ)

/-- A perturbation `((l_r, h_r)_r, Δs)` with `l_r ∈ C¹`, `h_r ∈ C²`. -/
def IsPerturbation {N R : ℕ} (l h : Fin R → Pt N → ℝ) : Prop :=
  ∀ r, ContDiff ℝ 1 (l r) ∧ ContDiff ℝ 2 (h r)

/-- Distance between perturbations (footnote 8's product topology). -/
noncomputable def pertDist {N R : ℕ} (l h : Fin R → Pt N → ℝ) (Δ : Pt N)
    (l' h' : Fin R → Pt N → ℝ) (Δ' : Pt N) : ℝ :=
  ∑ r, (ckNorm 1 (l r - l' r) + ckNorm 2 (h r - h' r)) + ‖Δ - Δ'‖

/-- The perturbed primitives `λ_r = e^{l_r} λ*_r`, `g_r = e^{h_r} g*_r / ∫_Γ e^{h_r} g*_r dm`,
`s = s* + Δs`. -/
noncomputable def perturbGroups {N R : ℕ} (GP : GroupPrimitives N R) (l h : Fin R → Pt N → ℝ)
    (Δ : Pt N) : GroupPrimitives N R where
  pi := GP.pi
  lam := fun r θ => Real.exp (l r θ) * GP.lam r θ
  g := fun r θ => Real.exp (h r θ) * GP.g r θ /
    ∫ θ' in simplex N, Real.exp (h r θ') * GP.g r θ' ∂(volH N)
  s := GP.s + Δ

/-- Definition 10: the property holds generically at `GP₀`. -/
def IsGenericAt {N R : ℕ} (GP₀ : GroupPrimitives N R) (prop : GroupPrimitives N R → Prop) :
    Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ O : Set ((Fin R → Pt N → ℝ) × (Fin R → Pt N → ℝ) × Pt N),
    (∀ o ∈ O, IsPerturbation o.1 o.2.1 ∧ pertDist o.1 o.2.1 o.2.2 0 0 0 < ε ∧
      (∀ i, 0 < GP₀.s i + o.2.2 i) ∧ (perturbGroups GP₀ o.1 o.2.1 o.2.2).Standing ∧
      prop (perturbGroups GP₀ o.1 o.2.1 o.2.2)) ∧
    (∀ o ∈ O, ∃ δ : ℝ, 0 < δ ∧ ∀ p : (Fin R → Pt N → ℝ) × (Fin R → Pt N → ℝ) × Pt N,
      IsPerturbation p.1 p.2.1 → pertDist p.1 p.2.1 p.2.2 0 0 0 < ε →
      pertDist p.1 p.2.1 p.2.2 o.1 o.2.1 o.2.2 < δ → p ∈ O) ∧
    (∀ p : (Fin R → Pt N → ℝ) × (Fin R → Pt N → ℝ) × Pt N,
      IsPerturbation p.1 p.2.1 → pertDist p.1 p.2.1 p.2.2 0 0 0 < ε →
      ∀ δ : ℝ, 0 < δ → ∃ o ∈ O, pertDist p.1 p.2.1 p.2.2 o.1 o.2.1 o.2.2 < δ)

end TargetingNoTransfers


