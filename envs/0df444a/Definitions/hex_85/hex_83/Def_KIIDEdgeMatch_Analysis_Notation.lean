-- Prove2me | Definitions.hex_85.hex_83.Def_KIIDEdgeMatch_Analysis_Notation
-- name    : KIIDEdgeMatch_Analysis_Notation
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:44:29.247643+00:00
-- url     : https://prove2.me/theorems/8583cea9-df92-5603-9b4f-549aa4492dcd
-- title:
--   Section 3 notation: $\hat V,\hat E,\bar E,\hat g,\bar g,w,F,\hat F,\bar F,\Delta$, $M(K,X,Y)$, $M_1,M_2$, $c(\rho,\epsilon,\epsilon')$, $b(z)$
-- statement:
--   Fix a maximum matching $M^*$ and $\rho$. $\hat V$ is the set of the $2n$ vertices covered by $M^*$; $\hat E$ is the set of edge types with both endpoints in $\hat V$, and $\bar E = E\setminus\hat E$. For the unconstrained Greedy on an arrival list $K$ of length $k$: $\hat g(k)$ and $\bar g(k)$ count its matched edges in $\hat E\setminus M^*$ and in $\bar E\cup M^*$; $w(k) = \hat g(k) + e^{\rho}\,\bar g(k)$. $F(k)$ (Definition 3.3) is the set of **free** edge types, both of whose endpoints are unmatched by Greedy; $\hat F(k) = F(k)\cap(\hat E\setminus M^*)$, $\bar F(k) = F(k)\cap(\bar E\cup M^*)$ and $\Delta(k) = |\hat F(k)| + e^\rho|\bar F(k)|$. Expectations over $k$ KIID arrivals are uniform averages over $E^k$.
--
--   $M(K,X,Y)$ runs Greedy on $K$ with the vertices of $X$ labelled matched at the start and then deletes every accepted edge with an endpoint in $Y$ (Appendix B). For Boosted Suggested Matching with a fixed $\rho$ and arrivals $\omega$, phase 1 is the first $\lfloor\rho m\rfloor$ rounds (those with $k\le\rho m$); $M_1$ is the set of edges selected there (edges of $M^*$ with both endpoints unmatched) and $M_2$ the set selected by Greedy in the remaining rounds with the vertices of $M_1$ matched; $m_2 = |M_2|$.
--
--   $c(\rho,\epsilon,\epsilon') = e^\rho + 1 + \ln\frac{2e^\rho-1}{e-1} - \frac{e(2e^\rho-1)}{e-1}\epsilon - \big(3e^\rho - 2 + \frac{2e^\rho-1}{e-1}\big)\cdot 2\epsilon'$ (Lemma 3.10) and $b(z) = (1-z)\ln\frac{1-z}{\epsilon+z} + (e^\rho-1)(1-2z)$ (Lemma 3.8).
--
--   **Formalization Note** The vertex counts $d_i,\delta_i$ of Definition 3.13 are used only inside the proof of Lemma 3.14 and are not defined.
-- source:
--   Yilong Feng, Haolong Li, Xiaowei Wu, Online Matching with KIID Edge Arrivals, arXiv:2606.16537v1, §3.1 pp. 11–12 (PDF 12–13), Definition 3.3 p. 12, §3.3 p. 15 (PDF 16), Lemmas 3.8 and 3.10, Appendix B p. 23 (PDF 24)

import Mathlib
import Definitions.hex_d0.hex_e3.Def_KIIDEdgeMatch_Core_Arrivals
import Definitions.hex_7a.hex_8a.Def_KIIDEdgeMatch_Core_Algorithms

namespace KIIDEdgeMatch

open Classical

noncomputable section

namespace TypeGraph

variable {V E : Type*} [Fintype V] [Fintype E] (G : TypeGraph V E)

/-- The expectation over `k` KIID arrivals of a quantity `X` of the realized arrival list
`(e_1, …, e_k)`. -/
def expectList (_G : TypeGraph V E) (k : ℕ) (X : List E → ℝ) : ℝ := expect k fun ω : Fin k → E => X (List.ofFn ω)

/-- `V̂`, the `2n` vertices matched in the maximum matching `M*` (arXiv:2606.16537v1, §3.1, p. 11,
PDF 12). `V̄ = V \ V̂` is its complement. -/
def Vhat (M : Finset E) : Set V := G.verts M

/-- `Ê`, the edge types with both endpoints in `V̂` (§3.1, p. 11). -/
def Ehat (M : Finset E) : Finset E := Finset.univ.filter fun e => ∀ v ∈ G.ends e, v ∈ G.Vhat M

/-- `Ē = E \ Ê` (§3.1, p. 11). -/
def Ebar (M : Finset E) : Finset E := Finset.univ \ G.Ehat M

/-- `ĝ` for one realization `K` of unconstrained Greedy: the number of matched edges in `Ê \ M*`
(§3.1, p. 11). -/
def gHat (M : Finset E) (K : List E) : ℕ := (G.greedySet ∅ K ∩ (G.Ehat M \ M)).card

/-- `ḡ` for one realization `K` of unconstrained Greedy: the number of matched edges in `Ē ∪ M*`
(§3.1, p. 11). -/
def gBar (M : Finset E) (K : List E) : ℕ := (G.greedySet ∅ K ∩ (G.Ebar M ∪ M)).card

/-- `w = ĝ + e^ρ · ḡ`, the weight of the matching of unconstrained Greedy on `K` (§3.1, p. 12,
PDF 13). -/
def w (M : Finset E) (ρ : ℝ) (K : List E) : ℝ := (G.gHat M K : ℝ) + Real.exp ρ * (G.gBar M K : ℝ)

/-- `F(k)`, the **free edges** after unconstrained Greedy has run on `K` (Definition 3.3, p. 12,
PDF 13): the edge types of `G` both of whose endpoints are not matched by Greedy. -/
def freeEdges (K : List E) : Finset E :=
  Finset.univ.filter fun e => ∀ v ∈ G.ends e, v ∉ G.verts (G.greedySet ∅ K)

/-- `F̂(k) = F(k) ∩ (Ê \ M*)` (Definition 3.3). -/
def freeHat (M : Finset E) (K : List E) : Finset E := G.freeEdges K ∩ (G.Ehat M \ M)

/-- `F̄(k) = F(k) ∩ (Ē ∪ M*)` (Definition 3.3). -/
def freeBar (M : Finset E) (K : List E) : Finset E := G.freeEdges K ∩ (G.Ebar M ∪ M)

/-- `Δ(k) = |F̂(k)| + e^ρ · |F̄(k)|`, the total weight of the free edges (§3.3, p. 15, PDF 16). -/
def Delta (M : Finset E) (ρ : ℝ) (K : List E) : ℝ :=
  ((G.freeHat M K).card : ℝ) + Real.exp ρ * ((G.freeBar M K).card : ℝ)

/-- The auxiliary matching `M(K, X, Y)` (Appendix B, proof of Lemma 3.2, p. 23, PDF 24): run Greedy
on the edge sequence `K` with the vertices of `X` labelled matched at the start, then delete every
accepted edge with at least one endpoint in `Y`. -/
def auxMatching (K : List E) (X Y : Set V) : Finset E :=
  (G.greedySet X K).filter fun e => ∀ v ∈ G.ends e, v ∉ Y

/-- The number of phase-1 rounds of Boosted Suggested Matching with parameter `ρ`: the rounds
`k ≤ ρ·m`, i.e. `⌊ρ m⌋` of them (§3, p. 11, PDF 12). -/
def phaseOneRounds (ρ : ℝ) : ℕ := ⌊ρ * G.m⌋₊

/-- `M₁` for one realization `ω` of the `m` arrivals of Boosted Suggested Matching with fixed `ρ`
(§3.1, p. 11): the edges selected in rounds `1, …, ⌊ρm⌋`, where an edge is selected iff it is in
`M*` and both endpoints are unmatched. -/
def bsmM1 (M : Finset E) (ρ : ℝ) (ω : List E) : Finset E :=
  G.runFrom (fun _ e => e ∈ M) ∅ 1 (ω.take (G.phaseOneRounds ρ)) ∅

/-- `M₂` for one realization `ω` (§3.1, p. 11): the edges selected in rounds `⌊ρm⌋ + 1, …, m`,
where Greedy runs with the vertices of `M₁` already matched. `m₂ = |M₂|`. -/
def bsmM2 (M : Finset E) (ρ : ℝ) (ω : List E) : Finset E :=
  G.greedySet (G.verts (G.bsmM1 M ρ ω)) (ω.drop (G.phaseOneRounds ρ))

end TypeGraph

/-- `c(ρ, ϵ, ϵ′)` of Lemma 3.10 (p. 16, PDF 17):
`e^ρ + 1 + ln((2e^ρ − 1)/(e − 1)) − (e(2e^ρ − 1)/(e − 1))·ϵ − (3e^ρ − 2 + (2e^ρ − 1)/(e − 1))·2ϵ′`. -/
def cConst (ρ ϵ ϵ' : ℝ) : ℝ :=
  Real.exp ρ + 1 + Real.log ((2 * Real.exp ρ - 1) / (Real.exp 1 - 1))
    - (Real.exp 1 * (2 * Real.exp ρ - 1) / (Real.exp 1 - 1)) * ϵ
    - (3 * Real.exp ρ - 2 + (2 * Real.exp ρ - 1) / (Real.exp 1 - 1)) * (2 * ϵ')

/-- `b(z) = (1 − z)·ln((1 − z)/(ϵ + z)) + (e^ρ − 1)·(1 − 2z)` of inequality (8) and Lemma 3.8
(p. 14, PDF 15); it is defined for `z ∈ (−ϵ, 1)`. -/
def bODE (ϵ ρ z : ℝ) : ℝ :=
  (1 - z) * Real.log ((1 - z) / (ϵ + z)) + (Real.exp ρ - 1) * (1 - 2 * z)

end

end KIIDEdgeMatch


