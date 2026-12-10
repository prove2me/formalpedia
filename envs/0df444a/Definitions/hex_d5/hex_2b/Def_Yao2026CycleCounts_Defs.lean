-- Prove2me | Definitions.hex_d5.hex_2b.Def_Yao2026CycleCounts_Defs
-- name    : Yao2026CycleCounts_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-10T10:13:14.648677+00:00
-- url     : https://prove2.me/theorems/d52b2a7e-5b47-5c98-8487-cd8e70546259
-- title:
--   Geometric random graph on the discrete circle: edge probabilities, cycles, degrees, a(m), A_alpha, gamma_k
-- statement:
--   Vertices ZMod N (N >= 1). rho u v = min((u-v).val, (v-u).val) is the circular distance. edgeProb c alpha u v = min(c/(N^(1-alpha) rho^alpha), 1); pEdge is the same on an unordered pair. offDiag N: the unordered pairs of distinct vertices. graphProb N c alpha E = product over possible edges e of (p_e if e in E else 1 - p_e): the law of the random edge set (independent edges). IsCycleEdges k C: C = {s(f i, f(i+1 mod k))} for an injective f : Fin k -> ZMod N (for k >= 3 this is a k-cycle, Definition 2.3). cycleCount k E: the number of k-cycles inside E (the paper's C_k). expCycles = E[C_k], probCycles = P(C_k = j), degree, probDegree = P(deg 0 = j), meanDegree = lambda_N = sum_v p(0,v). aInt alpha m = a(m) = 2 int_0^{1/2} u^(-alpha) cos(2 pi m u) du; Aconst alpha = A_alpha = 2(2pi)^(alpha-1) Gamma(1-alpha) sin(pi alpha/2); lam c alpha = 2^alpha c/(1-alpha); alphaK k = 1 - 1/k; gammaK c alpha k = (c^k/(2k))(a(0)^k + 2 sum_{m>=1} a(m)^k); qN and its discrete Fourier transform aN (the paper's q_N and a_N(m)); poissonPMF mu j = e^(-mu) mu^j/j!.
-- source:
--   X. Yao, Cycle Counts in a Geometric Random Graph on the Discrete Circle, arXiv:2612.12726 (2026), Sections 1 to 3

import Mathlib

/-!
# Definitions for X. Yao, "Cycle Counts in a Geometric Random Graph on the Discrete Circle"
(arXiv:2612.12726, 2026)

The vertex set is the discrete circle `T_N = ℤ/Nℤ`, written `ZMod N` (with `[NeZero N]`, so
`N ≥ 1`). Each unordered pair `{u, v}` of distinct vertices is an edge independently with
probability `p(u, v) = min {c / (N^(1-α) ρ(u, v)^α), 1}`, where
`ρ(u, v) = min {|u - v|, N - |u - v|}` is the circular distance.

* `rho u v` : the circular distance, `min ((u - v).val, (v - u).val)`.
* `edgeProb c α u v` : `min (c / (N^(1-α) * ρ(u,v)^α)) 1` (real powers). For `u = v` and
  `α > 0` this is `0`; only distinct pairs are used as edges.
* `pEdge c α` : the same probability as a function of an unordered pair `s(u, v)`.
* `offDiag N` : all unordered pairs of distinct vertices (the possible edges).
* `graphProb N c α E` : the probability that the random edge set equals `E`, for
  `E ⊆ offDiag N`: `∏_{e} (p_e if e ∈ E else 1 - p_e)` (independent edges). The sample space is
  `(offDiag N).powerset`.
* `IsCycleEdges k C` : `C` is the edge set of a `k`-cycle: there is an injective
  `f : Fin k → ZMod N` with `C = {s(f i, f (i+1 mod k)) : i}`. For `k ≥ 3` this is exactly the
  paper's Definition 2.3 (a connected edge set of size `k` in which every vertex has degree 2).
* `cycleCount k E` : the number of `k`-cycles contained in the edge set `E` (the paper's `C_k`).
* `expCycles N c α k = E[C_k]`, `probCycles N c α k j = P(C_k = j)`.
* `degree v E`, `probDegree N c α j = P(deg(0) = j)`, `meanDegree N c α = λ_N = E[deg(0)]`.
* `aInt α m = 2 ∫_0^{1/2} u^(-α) cos(2π m u) du` (the paper's `a(m)`), `Aconst α` is
  `A_α = 2 (2π)^(α-1) Γ(1-α) sin(πα/2)`, `lam c α = 2^α c / (1 - α)` (the paper's `λ`),
  `alphaK k = 1 - 1/k`, and
  `gammaK c α k = (c^k / (2k)) (a(0)^k + 2 Σ_{m ≥ 1} a(m)^k)` (the paper's `γ_k`).
* `qN N α x = N^(α-1) ρ(0, x)^(-α)` for `x ≠ 0`, `qN N α 0 = 0`, and its discrete Fourier
  transform `aN N α m = Σ_x qN N α x cos(2π m x / N)` (the paper's `a_N(m)`; `q_N` is even, so
  the transform is real).
* `poissonPMF μ j = e^(-μ) μ^j / j!`.
-/

open Finset

namespace Yao2026CycleCounts

/-- Circular distance `ρ(u, v) = min {|u - v|, N - |u - v|}` on `ℤ/Nℤ`. -/
def rho {N : ℕ} (u v : ZMod N) : ℕ := min (u - v).val (v - u).val

/-- Edge probability `p(u, v) = min {c / (N^(1-α) ρ(u, v)^α), 1}`. -/
noncomputable def edgeProb {N : ℕ} (c α : ℝ) (u v : ZMod N) : ℝ :=
  min (c / ((N : ℝ) ^ (1 - α) * (rho u v : ℝ) ^ α)) 1

/-- The edge probability as a function of an unordered pair. -/
noncomputable def pEdge {N : ℕ} (c α : ℝ) : Sym2 (ZMod N) → ℝ :=
  Sym2.lift ⟨fun u v => edgeProb c α u v, fun u v => by
    simp only [edgeProb, rho]
    rw [min_comm (u - v).val]⟩

/-- The possible edges: unordered pairs of distinct vertices. -/
def offDiag (N : ℕ) [NeZero N] : Finset (Sym2 (ZMod N)) :=
  Finset.univ.filter (fun e => ¬ e.IsDiag)

/-- Probability that the random edge set equals `E` (for `E ⊆ offDiag N`). -/
noncomputable def graphProb (N : ℕ) [NeZero N] (c α : ℝ) (E : Finset (Sym2 (ZMod N))) : ℝ :=
  ∏ e ∈ offDiag N, if e ∈ E then pEdge c α e else 1 - pEdge c α e

/-- `C` is the edge set of a `k`-cycle. -/
def IsCycleEdges {N : ℕ} (k : ℕ) (C : Finset (Sym2 (ZMod N))) : Prop :=
  ∃ f : Fin k → ZMod N, Function.Injective f ∧
    C = Finset.univ.image (fun i => s(f i, f (finRotate k i)))

open Classical in
/-- The number of `k`-cycles contained in the edge set `E`. -/
noncomputable def cycleCount {N : ℕ} (k : ℕ) (E : Finset (Sym2 (ZMod N))) : ℕ :=
  (E.powerset.filter (fun C => IsCycleEdges k C)).card

/-- `E[C_k]`, the expected number of `k`-cycles. -/
noncomputable def expCycles (N : ℕ) [NeZero N] (c α : ℝ) (k : ℕ) : ℝ :=
  ∑ E ∈ (offDiag N).powerset, graphProb N c α E * cycleCount k E

/-- `P(C_k = j)`. -/
noncomputable def probCycles (N : ℕ) [NeZero N] (c α : ℝ) (k j : ℕ) : ℝ :=
  ∑ E ∈ (offDiag N).powerset, if cycleCount k E = j then graphProb N c α E else 0

/-- The degree of vertex `v` in the edge set `E`. -/
def degree {N : ℕ} [NeZero N] (v : ZMod N) (E : Finset (Sym2 (ZMod N))) : ℕ :=
  (Finset.univ.filter (fun w => s(v, w) ∈ E)).card

/-- `P(deg(0) = j)`. -/
noncomputable def probDegree (N : ℕ) [NeZero N] (c α : ℝ) (j : ℕ) : ℝ :=
  ∑ E ∈ (offDiag N).powerset, if degree 0 E = j then graphProb N c α E else 0

/-- `λ_N = Σ_v p(0, v)`, the expected degree of a vertex. -/
noncomputable def meanDegree (N : ℕ) [NeZero N] (c α : ℝ) : ℝ :=
  ∑ v : ZMod N, edgeProb c α 0 v

/-- `a(m) = 2 ∫_0^{1/2} u^(-α) cos(2π m u) du`. -/
noncomputable def aInt (α : ℝ) (m : ℕ) : ℝ :=
  2 * ∫ u in (0 : ℝ)..(1 / 2), u ^ (-α) * Real.cos (2 * Real.pi * m * u)

/-- `A_α = 2 (2π)^(α-1) Γ(1-α) sin(πα/2)`. -/
noncomputable def Aconst (α : ℝ) : ℝ :=
  2 * (2 * Real.pi) ^ (α - 1) * Real.Gamma (1 - α) * Real.sin (Real.pi * α / 2)

/-- The limiting mean degree `λ = 2^α c / (1 - α)`. -/
noncomputable def lam (c α : ℝ) : ℝ := 2 ^ α * c / (1 - α)

/-- The threshold `α_k = 1 - 1/k`. -/
noncomputable def alphaK (k : ℕ) : ℝ := 1 - 1 / (k : ℝ)

/-- `γ_k = (c^k / (2k)) (a(0)^k + 2 Σ_{m ≥ 1} a(m)^k)`. -/
noncomputable def gammaK (c α : ℝ) (k : ℕ) : ℝ :=
  c ^ k / (2 * k) * (aInt α 0 ^ k + 2 * ∑' m : ℕ, aInt α (m + 1) ^ k)

/-- `q_N(x) = N^(α-1) ρ(0, x)^(-α)` for `x ≠ 0`, and `q_N(0) = 0`. -/
noncomputable def qN (N : ℕ) (α : ℝ) (x : ZMod N) : ℝ :=
  if x = 0 then 0 else (N : ℝ) ^ (α - 1) * (rho 0 x : ℝ) ^ (-α)

/-- `a_N(m) = Σ_x q_N(x) cos(2π m x / N)`, the discrete Fourier transform of `q_N`. -/
noncomputable def aN (N : ℕ) [NeZero N] (α : ℝ) (m : ZMod N) : ℝ :=
  ∑ x : ZMod N, qN N α x * Real.cos (2 * Real.pi * (m.val : ℝ) * (x.val : ℝ) / N)

/-- The Poisson probability mass function. -/
noncomputable def poissonPMF (μ : ℝ) (j : ℕ) : ℝ :=
  Real.exp (-μ) * μ ^ j / (j.factorial : ℝ)

end Yao2026CycleCounts


