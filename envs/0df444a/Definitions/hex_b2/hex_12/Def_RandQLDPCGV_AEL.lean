-- Prove2me | Definitions.hex_b2.hex_12.Def_RandQLDPCGV_AEL
-- name    : RandQLDPCGV_AEL
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:37:57.583483+00:00
-- url     : https://prove2.me/theorems/b212e5bb-b8e6-5a54-a654-1b258dc335ef
-- title:
--   Bipartite expanders (mixing property) and the AEL code $\tilde L_{\rm AEL}=\Phi(L_{\rm base})\oplus L_0^{\oplus n}$
-- statement:
--   **Bipartite graphs.** A $\Delta$-regular bipartite (multi)graph $G=(U,V,E)$ with $U=V=[n]$ has edges $E=U\times[\Delta]$ (the $j$-th edge at the left vertex $u$) and a right endpoint map $E\to V$ under which every right vertex has exactly $\Delta$ edges. $E(S,T)$ is the number of edges between $S\subseteq U$ and $T\subseteq V$. An $(n,\lambda,\Delta)$ bipartite expander satisfies the **expander mixing lemma** (Definition 5.3):
--   $$\Big|E(S,T)-\frac{\Delta}{n}|S||T|\Big|\le\lambda\Delta\sqrt{|S||T|}\qquad\forall S\subseteq U,\ T\subseteq V.$$
--   For labels $f:E\to M$, $\mathrm{Supp}_V(f)=\{v:f_v\ne0\}$, $\mathrm{Supp}_U(f)=\{u:f|_u\ne0\}$, and the weight of the left view $f|_u$ is the number of nonzero labels at $u$.
--
--   **AEL construction** (Definition 5.5). Let $q=p^b$, $L_{\rm base}\le\mathbb F_p^{2bkn}$ a stabilizer code over $q^k$, $L_0\le\mathbb F_p^{2b\Delta}$ a $[[\Delta,k]]_q$ code and $\varphi_u$ inner encodings for $L_0$. Then $\tilde L_{\rm AEL}=\Phi(L_{\rm base})\oplus L_0^{\oplus n}\le(\mathbb F_q^2)^{n\Delta}$, viewed as functions $E\to\mathbb F_q^2$, and $L_{\rm AEL}$ is obtained by bundling the $\Delta$ labels at each right vertex. $A_{\le\tau n}(L_{\rm AEL})$ is the number of its vectors of weight at most $\tau n$.
--
--   The AEL codes are the low-degeneracy QLDPC outer codes of Section 5.
--
--   **Formalization Note** The spectral condition of Definition 5.3 is used only through the mixing inequality it implies. Since folding $f\mapsto(f_v)_{v\in V}$ is injective and the weight of the folded vector is $|\mathrm{Supp}_V(f)|$, $A_{\le\tau n}(L_{\rm AEL})$ is computed as the number of $f\in\tilde L_{\rm AEL}$ with $|\mathrm{Supp}_V(f)|\le\tau n$. A $q$-ary symbol is a block of $b$ pairs of $\mathbb F_p$.
-- source:
--   Mittal, Srivastava, Tulsiani, Wootters, Random Quantum LDPC Codes Approaching the Gilbert–Varshamov Bound, arXiv:2610.02648v1, Section 5.1, pp. 22–23 (PDF 24–25): Definitions 5.3 and 5.5

import Mathlib
import Definitions.hex_80.hex_5d.Def_RandQLDPCGV_Concat

/-!
# Bipartite expanders (mixing property) and the AEL construction

Mittal, Srivastava, Tulsiani, Wootters, arXiv:2610.02648v1, Section 5.1 (pp. 22–23, PDF 24–25):
Definition 5.3 (bipartite expanders and the expander mixing lemma), Definition 5.5 (the AEL
construction `L̃_AEL = Φ(L_base) ⊕ L_0^{⊕n}`, folded along the expander), the views `f|_u`, `f_v`
and the supports `Supp_U(f)`, `Supp_V(f)`, and the count `A_{≤τn}(L_AEL)` of Proposition 5.7.

**Formalization Note.**
* A `∆`-regular bipartite (multi)graph `G = (U, V, E)` with `U = V = [n]` is given by its edge set
  `E = U × [∆]` (edge `(u, j)` is the `j`-th edge at the left vertex `u`; this is the labelling of
  the `∆` edges at each left vertex used to view `L̃_AEL ⊆ (F_q²)^{n∆}` as functions on `E`) and the
  right endpoint map `nbr : E → V`; right `∆`-regularity is `|nbr⁻¹(v)| = ∆`. Parallel edges are
  allowed.
* The expander condition is used through the expander mixing lemma it implies (Definition 5.3):
  `|E(S,T) − ∆|S||T|/n| ≤ λ∆√(|S||T|)` for all `S ⊆ U`, `T ⊆ V`. The spectral condition (normalized
  second singular value `≤ λ`) is not formalized; graphs satisfying it satisfy the mixing property.
* In the AEL construction, `q = p^b`; a `q`-ary symbol is a block of `b` pairs (`F_q² ≅ F_p^{2b}`), a
  `q^k`-ary base symbol a block of `k·b` pairs. `L_base ⩽ QV p ([n] × ([k] × [b]))`,
  `L_0 ⩽ QV p ([∆] × [b])`, the encodings `φ_u : F_p^{2bk} → F_p^{2b∆}` are inner encodings for `L_0`
  (Definition 2.4), and `L̃_AEL ⩽ QV p ([n] × ([∆] × [b]))`, whose coordinate `(u, (j, ℓ))` is the
  `ℓ`-th pair of the label of the edge `(u, j)`.
* Folding `f ↦ (f_v)_{v ∈ V}` is injective and linear, and the `q^∆`-ary weight of the folded vector
  is `|Supp_V(f)|`; so `A_{≤τn}(L_AEL)` is the number of `f ∈ L̃_AEL` with `|Supp_V(f)| ≤ τn`.
-/

namespace RandQLDPCGV

open scoped BigOperators

section Graph

variable {n Δ : ℕ}

/-- `E(S, T)`: the number of edges between `S ⊆ U` and `T ⊆ V`. -/
noncomputable def edgeCount (nbr : Fin n × Fin Δ → Fin n) (S T : Finset (Fin n)) : ℕ := by
  classical exact (Finset.univ.filter fun e : Fin n × Fin Δ => e.1 ∈ S ∧ nbr e ∈ T).card

/-- Every right vertex has exactly `∆` incident edges (the graph is `∆`-regular). -/
def IsRightRegular (nbr : Fin n × Fin Δ → Fin n) : Prop := by
  classical exact ∀ v, (Finset.univ.filter fun e : Fin n × Fin Δ => nbr e = v).card = Δ

/-- The expander mixing property of an `(n, λ, ∆)` bipartite expander (Definition 5.3):
`|E(S,T) − (∆/n)|S||T|| ≤ λ ∆ √(|S||T|)` for all `S ⊆ U`, `T ⊆ V`. -/
def HasMixing (nbr : Fin n × Fin Δ → Fin n) (lam : ℝ) : Prop :=
  ∀ S T : Finset (Fin n),
    |(edgeCount nbr S T : ℝ) - (Δ : ℝ) / n * S.card * T.card| ≤
      lam * Δ * Real.sqrt ((S.card : ℝ) * T.card)

variable {M : Type*} [Zero M]

/-- `Supp_V(f) = {v ∈ V : f_v ≠ 0}` for edge labels `f : E → M`. -/
noncomputable def rightSupp (nbr : Fin n × Fin Δ → Fin n) (f : Fin n × Fin Δ → M) :
    Finset (Fin n) := by
  classical exact Finset.univ.filter fun v => ∃ e, nbr e = v ∧ f e ≠ 0

/-- `Supp_U(f) = {u ∈ U : f|_u ≠ 0}`. -/
noncomputable def leftSupp (f : Fin n × Fin Δ → M) : Finset (Fin n) := by
  classical exact Finset.univ.filter fun u => ∃ j, f (u, j) ≠ 0

/-- The weight of the left view `f|_u ∈ M^∆`: the number of nonzero labels at `u`. -/
noncomputable def leftViewWt (f : Fin n × Fin Δ → M) (u : Fin n) : ℕ := by
  classical exact (Finset.univ.filter fun j => f (u, j) ≠ 0).card

end Graph

section AEL

variable {p n Δ k b : ℕ}

/-- The label `f_e ∈ F_q² ≅ F_p^{2b}` of the edge `e = (u, j)` of `f ∈ QV p ([n] × ([∆] × [b]))`. -/
def edgeLabel (f : QV p (Fin n × (Fin Δ × Fin b))) (e : Fin n × Fin Δ) : QV p (Fin b) :=
  fun ℓ => f (e.1, (e.2, ℓ))

/-- Definition 5.5: `L̃_AEL = Φ(L_base) ⊕ L_0^{⊕n}`, the concatenation of `L_base` with the inner code
`L_0` and encodings `φ_u` in every coordinate. -/
def aelTilde (Lbase : Submodule (ZMod p) (QV p (Fin n × (Fin k × Fin b))))
    (L0 : Submodule (ZMod p) (QV p (Fin Δ × Fin b)))
    (φ : Fin n → (QV p (Fin k × Fin b) →ₗ[ZMod p] QV p (Fin Δ × Fin b))) :
    Submodule (ZMod p) (QV p (Fin n × (Fin Δ × Fin b))) :=
  concat Lbase (fun _ => L0) φ

/-- `A_{≤τn}(L_AEL)`: the number of `f ∈ L̃_AEL` whose folded vector `(f_v)_{v∈V}` has weight
`|Supp_V(f)| ≤ τn` (Proposition 5.7). -/
noncomputable def aelCountLe (nbr : Fin n × Fin Δ → Fin n)
    (Lbase : Submodule (ZMod p) (QV p (Fin n × (Fin k × Fin b))))
    (L0 : Submodule (ZMod p) (QV p (Fin Δ × Fin b)))
    (φ : Fin n → (QV p (Fin k × Fin b) →ₗ[ZMod p] QV p (Fin Δ × Fin b))) (τ : ℝ) : ℕ :=
  {f | f ∈ aelTilde Lbase L0 φ ∧ ((rightSupp nbr (edgeLabel f)).card : ℝ) ≤ τ * n}.ncard

end AEL

end RandQLDPCGV


