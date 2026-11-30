-- Prove2me | Definitions.hex_40.hex_4c.Def_AMPLowDeg_RankOne_Lib
-- name    : AMPLowDeg_RankOne_Lib
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T23:04:07.475238+00:00
-- url     : https://prove2.me/theorems/404c67a4-fb75-5bea-8578-1f829b478501
-- title:
--   Auxiliary vocabulary: formal cumulants, posterior moments, attached forests
-- statement:
--   Auxiliary vocabulary for the proof of Theorem 1.2 of Li, *Almost Sharp Equivalence between AMP and Low-Degree Polynomials* (STOC 2027 #180), building on the mission definitions `Model`, `Cumulant`, `Potential`, `Aux`, `Graph`.
--
--   1. **Formal cumulant.** For a moment functional $m$ on finite subsets of an index set and a finite set $S$,
--   $$\mathrm{fcum}(m,S)=\sum_{P\in\Pi(S)}(-1)^{|P|-1}(|P|-1)!\prod_{A\in P}m(A),$$
--   the partition formula (2.3) with the moments replaced by an arbitrary functional. With $m(A)=\mathbb E[\prod_{j\in A}B_j]$ and $S$ the whole index set this is the joint cumulant $\mathrm{Cum}(B)$.
--   2. **PolySmooth.** A function $f:\mathbb R\to\mathbb R$ is *PolySmooth* if it is $C^\infty$ and every derivative satisfies $|f^{(j)}(x)|\le C_j(1+|x|)^{L_j}$.
--   3. **Posterior moments** $\mu_k(h)=\int x^k\,\pi_{s,h}(dx)$ for the scalar posterior (4.1).
--   4. **Gaussian average** $\mathrm{gAvg}(s,t,f)=\mathbb E_{z\sim\mathcal N(0,1)}[f(st+\sqrt s z)]$, the conditional expectation of $f(H)$ given $\Theta=t$ for $H=s\Theta+\sqrt sZ$; and the coefficients $a_k=\mathbb E_{t\sim\pi}[\mathrm{gAvg}(s,t,\eta_s^{(k)})^2]$ of the proof of Lemma 2.4 (p. 13).
--   5. **Single-edge multi-index** $\mathrm{edgeIdx}(v,w)$ and **attached forests**: $F$ is attached to a base set $V_0\subseteq[n]$ if it is obtained from the empty multigraph by repeatedly adding a pendant edge $\{v,w\}$ with $w\in V_0\cup V(F)$ and $v\notin V_0\cup V(F)$ (the trees hanging off a core, p. 14).
--   6. **Occurrence counts** $\mathrm{occ}(A,i)$: the number of factors $\theta_i$ in the product of the cumulant variables $(\theta_r, x_e(\theta))$ indexed by $A$.
--   7. **Field derivative of a graph cumulant in partition form**: for a multi-index $k\in\mathbb N_0^{n}$,
--   $$\partial^kC_\alpha(h)=\sum_{P\in\Pi}(-1)^{|P|-1}(|P|-1)!\prod_{i=1}^n\Big(\prod_{A\in P}\mu_{\mathrm{occ}(A,i)}\Big)^{(k_i)}(h_i),$$
--   which for $k=0$ is $C_\alpha(h)$ of (4.3) written through independence of the coordinates.
-- source:
--   Zhangsong Li, Almost Sharp Equivalence between AMP and Low-Degree Polynomials, STOC 2027 submission #180, https://github.com/sigact-stoc/stoc2027/releases/download/papers-1/180.pdf, Sections 2-6 (eq. (2.3), (4.1)-(4.3), proofs of Lemmas 2.4, 6.1)

import Mathlib
import Definitions.hex_39.hex_a5.Def_AMPLowDeg_RankOne_Model
import Definitions.hex_63.hex_42.Def_AMPLowDeg_RankOne_Cumulant
import Definitions.hex_20.hex_d3.Def_AMPLowDeg_RankOne_Potential
import Definitions.hex_10.hex_a3.Def_AMPLowDeg_RankOne_Aux
import Definitions.hex_b4.hex_21.Def_AMPLowDeg_RankOne_Graph

open MeasureTheory ProbabilityTheory

namespace AMPLowDeg.RankOne

/-- The formal joint cumulant of a moment functional `m` on the finite index set `S`:
`Σ_{P ∈ Π(S)} (−1)^{|P|−1}(|P|−1)! Π_{A ∈ P} m(A)`. For `m(A) = E[Π_{j∈A} B_j]` and
`S = univ` this is `cum μ B`. -/
noncomputable def fcum {ι : Type*} [DecidableEq ι] (m : Finset ι → ℝ) (S : Finset ι) : ℝ :=
  ∑ P : Finpartition S, cumCoeff P.parts.card * ∏ A ∈ P.parts, m A

/-- Smooth functions all of whose derivatives grow at most polynomially. -/
def PolySmooth (f : ℝ → ℝ) : Prop :=
  ContDiff ℝ ((⊤ : ℕ∞) : WithTop ℕ∞) f ∧
    ∀ j : ℕ, ∃ C : ℝ, ∃ L : ℕ, ∀ x : ℝ, |iteratedDeriv j f x| ≤ C * (1 + |x|) ^ L

/-- The posterior moment `μ_k(h) = ∫ x^k π_{s,h}(dx)`. -/
noncomputable def muPost (π : Measure ℝ) (s : ℝ) (k : ℕ) (h : ℝ) : ℝ :=
  ∫ x, x ^ k ∂(post π s h)

/-- Gaussian average `E_z[f(s t + √s z)]`, `z ∼ 𝒩(0,1)`: the conditional expectation of
`f(H)` given `Θ = t` for the field `H = sΘ + √s Z`. -/
noncomputable def gAvg (s t : ℝ) (f : ℝ → ℝ) : ℝ :=
  ∫ z, f (s * t + Real.sqrt s * z) ∂(gaussianReal 0 1)

/-- `a_k = E[(E[η^{(k)}(H) | Θ])²]` (proof of Lemma 2.4). -/
noncomputable def aCoef (π : Measure ℝ) (s : ℝ) (k : ℕ) : ℝ :=
  ∫ t, (gAvg s t (iteratedDeriv k (eta π s))) ^ 2 ∂π

/-- The multi-index with a single copy of the edge `{v, w}`. -/
noncomputable def edgeIdx {n : ℕ} (v w : Fin n) : Edge n → ℕ :=
  fun e => if e = mkEdge v w then 1 else 0

/-- `F` is a forest attached to the base set `V0`: it is obtained from `0` by repeatedly adding a
pendant edge `{v, w}` whose old endpoint `w` lies in `V0` or in the current forest and whose new
endpoint `v` is fresh (outside `V0` and the current forest). -/
inductive Attached {n : ℕ} (V0 : Finset (Fin n)) : (Edge n → ℕ) → Prop
  | zero : Attached V0 0
  | step {F : Edge n → ℕ} (v w : Fin n) : Attached V0 F → (w ∈ V0 ∨ w ∈ vertexSet F) →
      v ∉ V0 → v ∉ vertexSet F → Attached V0 (F + edgeIdx v w)

/-- The number of occurrences of the coordinate `θ_i` in the product of the variables of
`cumVars r α` indexed by `A`. -/
noncomputable def occ {n : ℕ} (r : Fin n) (α : Edge n → ℕ) (A : Finset (CumIdx α)) (i : Fin n) : ℕ :=
  ∑ j ∈ A, (match j with
    | none => if r = i then 1 else 0
    | some ⟨e, _⟩ => incid e i)

/-- The field derivative `∂^k C_α(h)` written through the partition formula, each block moment
being the product over coordinates of posterior moments: for `k = 0` this is `C_α(h)`. -/
noncomputable def CcumD (π : Measure ℝ) {n : ℕ} (s : ℝ) (r : Fin n) (α : Edge n → ℕ)
    (k : Fin n → ℕ) (h : Fin n → ℝ) : ℝ :=
  ∑ P : Finpartition (Finset.univ : Finset (CumIdx α)), cumCoeff P.parts.card *
    ∏ i, iteratedDeriv (k i) (fun x => ∏ A ∈ P.parts, muPost π s (occ r α A i) x) (h i)

end AMPLowDeg.RankOne


