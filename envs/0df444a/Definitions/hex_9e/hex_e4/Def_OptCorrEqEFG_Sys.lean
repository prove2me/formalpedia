-- Prove2me | Definitions.hex_9e.hex_e4.Def_OptCorrEqEFG_Sys
-- name    : OptCorrEqEFG_Sys
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-16T19:45:13.181564+00:00
-- url     : https://prove2.me/theorems/9ee46000-f0ab-55cd-8e5e-29fed6ac11d4
-- title:
--   Relevant histories and the linear systems Sys(S)
-- statement:
--   For $S\subseteq\Sigma$, $\mathrm{Sys}(S)$ is a system of linear constraints over real variables $x_{\boldsymbol\sigma}$ ($\boldsymbol\sigma\in S$), $p_{\boldsymbol h}$ and payoff variables $e,d$:
--
--   * (C1) $0\le x_{\boldsymbol\sigma}\le1$; (C2) $\sum_{\boldsymbol\sigma\in S}x_{\boldsymbol\sigma}=1$; (C3$(S,H)$) $p_{\boldsymbol h}=\sum_{\boldsymbol\sigma\in S}x_{\boldsymbol\sigma}\mathbb 1_{\boldsymbol\sigma}[\boldsymbol h]$ for $\boldsymbol h\in H$;
--   * (11) $\sum_{v\in\mathcal L}\omega(u(v))P_C(v)p_{\boldsymbol h(v)}\ge\lambda$;
--   * EFCE: (7) $e_{I,a}=\sum_vu_i(v)P_C(v)p_{\boldsymbol h(v)}\mathbb 1_{I,a}[v]$; (8) $d^{I,\neg a}_{I',a'}=\sum_{v:h_i(v)=h}u_i(v)P_C(v)p_{\rho(v)[a]}+\sum_{J:h_i(J)=h}d^{I,\neg a}_J$ with $h=h_i(I')\cdot(I',a')$, for $I\preceq I'$; (9) $d^{I,\neg a}_{I'}\ge d^{I,\neg a}_{I',a'}$; (10) $e_{I,a}\ge d^{I,\neg a}_I$;
--   * EFCCE: (13) $e_I=\sum_vu_i(v)P_C(v)p_{\boldsymbol h(v)}\mathbb 1_I[v]$; (14)–(16) as (8)–(10) with $\boldsymbol h(v)[I]$;
--   * NFCCE: (17) $e^i=\sum_vu_i(v)P_C(v)p_{\boldsymbol h(v)}$; (18) $d^i_h=\sum_{v:h_i(v)=h}u_i(v)P_C(v)p_{\boldsymbol h(v)[\varepsilon]_i}+\sum_{J:h_i(J)=h}d^i_J$ for prefixes $h$ of leaf histories; (19) $d^i_{I'}\ge d^i_{h_i(I')\cdot(I',a')}$; (20) $e^i\ge d^i_\varepsilon$;
--   * AFCE: (7); (21) $d^{\neg a}_{(I,a')}=\sum_{v:h_i(I)\cdot(I,a')\preceq h_i(v)}u_i(v)P_C(v)p_{\boldsymbol h(v)[I\to a]}$; (22) $e_{I,a}\ge d^{\neg a}_{(I,a')}$;
--   * AFCCE: (13); (23) $d_{(I,a')}=\sum_{v:h_i(I)\cdot(I,a')\preceq h_i(v)}u_i(v)P_C(v)p_{\boldsymbol h(v)[\bar I]}$; (24) $e_I\ge d_{(I,a')}$.
--
--   The relevant histories are $\mathcal{RH}=\{\boldsymbol h(v)\}$ together with the deviation tuples, which replace player $i$'s component of $\boldsymbol h(v)$ by $h_i(I)\cdot(I,a)$ (EFCE), $h_i(I)$ (EFCCE), $\varepsilon$ (NFCCE), $h_i(I)\cdot(I,a)\cdot h'$ (AFCE) or $h_i(I)\cdot h'$ (AFCCE), where $h_i(v)=h_i(I)\cdot(I,a')\cdot h'$ and $v$ is below $I$ for the last two.
--
--   **Formalization Note** The variables are functions on all indices; unused indices occur in no constraint. Proposition 11's system uses $\mathcal R^{\mathrm{AFCCE}}$ in (C3), as defined on p. 42 (p. 43 prints $\mathcal R^{\mathrm{AFCE}}$).
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, arXiv:2507.11509v2, Appendix D, pp. 31–33; Appendix E, pp. 36–43

import Mathlib
import Definitions.hex_00.hex_c6.Def_OptCorrEqEFG_Game

set_option autoImplicit false

namespace OptCorrEqEFG

open Classical

/-!
# Relevant histories and the linear systems `Sys(S)` of Appendices D and E

Cheval, Horn, Paul and Shirmohammadi, *On the Complexity of the Optimal Correlated Equilibria in
Extensive-Form Games*, arXiv:2507.11509v2, Appendix D (pp. 31–36) and Appendix E (pp. 36–43).

For a set `S ⊆ Σ` of pure profiles, `Sys(S)` is a system of linear constraints over real
variables: `x_𝝈` (`𝝈 ∈ S`), `p_𝒉` (`𝒉` a relevant history tuple), and the payoff variables of each
notion (`e`, `d`). It consists of
* `(C1(S))` `0 ≤ x_𝝈 ≤ 1` for `𝝈 ∈ S`; `(C2(S))` `Σ_{𝝈 ∈ S} x_𝝈 = 1`;
  `(C3(S, H))` `p_𝒉 = Σ_{𝝈 ∈ S} x_𝝈 𝟙_𝝈[𝒉]` for `𝒉 ∈ H`, with `H` the relevant histories `𝓡` of
  the notion (p. 32);
* `(11)` `Σ_{v ∈ 𝓛} ω(u_1(v), …, u_n(v)) P_C(v) p_{𝒉(v)} ≥ λ` (p. 33);
* the notion's payoff and incentive constraints: (7)–(10) for EFCE (pp. 32–33), (13)–(16) for
  EFCCE (p. 37), (17)–(20) for NFCCE (p. 39), (7), (21), (22) for AFCE (p. 41), (13), (23),
  (24) for AFCCE (pp. 42–43).

The honest histories are `𝓡𝓗 = {𝒉(v) | v ∈ 𝓛}` (p. 31). The deviation history tuples replace
player `i`'s component of `𝒉(v)`:
* EFCE (p. 31): `ρ(v)[a] = (…, h_i(I)·(I, a), …)` for every `i`, `I ∈ 𝓘_i`, `a ∈ A(I)`, `v ∈ 𝓛`;
* EFCCE (p. 37): `𝒉(v)[I] = (…, h_i(I), …)` for every `i`, `I ∈ 𝓘_i`, `v ∈ 𝓛`;
* NFCCE (p. 39): `𝒉(v)[ε]_i = (…, ε, …)` for every `i`, `v ∈ 𝓛`;
* AFCE (pp. 40–41): `𝒉(v)[I → a] = (…, h_i(I)·(I, a)·h', …)` where `h_i(v) = h_i(I)·(I, a')·h'`, for
  every `i`, `I ∈ 𝓘_i`, `a ∈ A(I)` and leaf `v` with `𝟙_I[v] = 1`;
* AFCCE (p. 42): `𝒉(v)[Ī] = (…, h_i(I)·h', …)` where `h_i(v) = h_i(I)·(I, a)·h'`, for every `i`,
  `I ∈ 𝓘_i` and leaf `v` with `𝟙_I[v] = 1`.

**Formalization Note.**
* "`Sys(S)` admits a solution" is the existence of real values of all its variables satisfying
  every constraint. The variables `p`, `e`, `d` are functions on all indices; only the indices the
  paper uses are constrained, and the others do not occur in any constraint.
* In the AFCE and AFCCE tuples, `h'` is `h_i(v)` with its first `|h_i(I)| + 1` pairs removed, which
  is the paper's `h'` whenever `h_i(v) = h_i(I)·(I, a')·h'` (every leaf below `I` under perfect
  recall).
* `ω(u_1(v), …, u_n(v)) = Σ_i ω_i u_i(v)` for the linear objective with coefficients `ω_i`.
* **Proposition 11 (typo).** The statement on p. 43 lists `(C3(S, 𝓡^AFCE))`; the AFCCE system is
  defined on p. 42 with `(C3(S, 𝓡^AFCCE))`, and the AFCCE deviation tuples `𝒉(v)[Ī]` are in
  `𝓡^AFCCE` only. `SysAFCCE` uses `𝓡^AFCCE`.
-/

namespace EFG

variable {V : Type} [Fintype V] [DecidableEq V] (G : EFG V)

/-! ### Relevant histories -/

/-- `𝓡𝓗 = {𝒉(v) | v ∈ 𝓛}`, the honest relevant histories (p. 31). -/
noncomputable def relHonest : Finset G.HTuple := G.leaves.image G.histTuple

/-- `ρ(v)[a]` for `a ∈ A(I)`, `I ∈ 𝓘_i` (p. 31). -/
noncomputable def devEFCE (v : V) (i : Fin G.n) (I a : ℕ) : G.HTuple :=
  Function.update (G.histTuple v) i (G.infoHist i I ++ [(I, a)])

/-- `𝒉(v)[I]` for EFCCE (p. 37). -/
noncomputable def devEFCCE (v : V) (i : Fin G.n) (I : ℕ) : G.HTuple :=
  Function.update (G.histTuple v) i (G.infoHist i I)

/-- `𝒉(v)[ε]_i` for NFCCE (p. 39). -/
noncomputable def devNFCCE (v : V) (i : Fin G.n) : G.HTuple :=
  Function.update (G.histTuple v) i []

/-- `𝒉(v)[I → a]` for AFCE (p. 40): `h_i(I)·(I, a)·h'` where `h_i(v) = h_i(I)·(I, a')·h'`. -/
noncomputable def devAFCE (v : V) (i : Fin G.n) (I a : ℕ) : G.HTuple :=
  Function.update (G.histTuple v) i
    (G.infoHist i I ++ [(I, a)] ++ (G.hist i v).drop ((G.infoHist i I).length + 1))

/-- `𝒉(v)[Ī]` for AFCCE (p. 42): `h_i(I)·h'` where `h_i(v) = h_i(I)·(I, a)·h'`. -/
noncomputable def devAFCCE (v : V) (i : Fin G.n) (I : ℕ) : G.HTuple :=
  Function.update (G.histTuple v) i
    (G.infoHist i I ++ (G.hist i v).drop ((G.infoHist i I).length + 1))

/-- `𝓡^EFCE = 𝓡𝓗 ∪ {ρ(v)[a] | i, I ∈ 𝓘_i, a ∈ A(I), v ∈ 𝓛}` (p. 31). -/
noncomputable def relEFCE : Finset G.HTuple :=
  G.relHonest ∪ Finset.univ.biUnion fun i : Fin G.n =>
    Finset.univ.biUnion fun I : Fin (G.numInfo i) =>
      Finset.univ.biUnion fun a : Fin (G.numAct i I.val) =>
        G.leaves.image fun v => G.devEFCE v i I.val a.val

/-- `𝓡^EFCCE = 𝓡𝓗 ∪ {𝒉(v)[I] | i, I ∈ 𝓘_i, v ∈ 𝓛}` (p. 37). -/
noncomputable def relEFCCE : Finset G.HTuple :=
  G.relHonest ∪ Finset.univ.biUnion fun i : Fin G.n =>
    Finset.univ.biUnion fun I : Fin (G.numInfo i) =>
      G.leaves.image fun v => G.devEFCCE v i I.val

/-- `𝓡^NFCCE = 𝓡𝓗 ∪ {𝒉(v)[ε]_i | i, v ∈ 𝓛}` (p. 39). -/
noncomputable def relNFCCE : Finset G.HTuple :=
  G.relHonest ∪ Finset.univ.biUnion fun i : Fin G.n =>
    G.leaves.image fun v => G.devNFCCE v i

/-- `𝓡^AFCE = 𝓡𝓗 ∪ {𝒉(v)[I → a] | i, I ∈ 𝓘_i, a ∈ A(I), v ∈ 𝓛, 𝟙_I[v] = 1}` (p. 41). -/
noncomputable def relAFCE : Finset G.HTuple :=
  G.relHonest ∪ Finset.univ.biUnion fun i : Fin G.n =>
    Finset.univ.biUnion fun I : Fin (G.numInfo i) =>
      Finset.univ.biUnion fun a : Fin (G.numAct i I.val) =>
        (G.leaves.filter fun v => G.BelowInfo i I.val v).image fun v => G.devAFCE v i I.val a.val

/-- `𝓡^AFCCE = 𝓡𝓗 ∪ {𝒉(v)[Ī] | i, I ∈ 𝓘_i, v ∈ 𝓛, 𝟙_I[v] = 1}` (p. 42). -/
noncomputable def relAFCCE : Finset G.HTuple :=
  G.relHonest ∪ Finset.univ.biUnion fun i : Fin G.n =>
    Finset.univ.biUnion fun I : Fin (G.numInfo i) =>
      (G.leaves.filter fun v => G.BelowInfo i I.val v).image fun v => G.devAFCCE v i I.val

/-! ### The constraints shared by all systems -/

/-- `(C1(S))`, `(C2(S))` and `(C3(S, H))` (p. 32). -/
def SysC (S : Finset G.Prof) (H : Finset G.HTuple) (x : G.Prof → ℝ) (p : G.HTuple → ℝ) :
    Prop :=
  (∀ σ ∈ S, 0 ≤ x σ ∧ x σ ≤ 1) ∧ (∑ σ ∈ S, x σ = 1) ∧
  ∀ h ∈ H, p h = ∑ σ ∈ S, x σ * ind (G.ProfConsH σ h)

/-- Equation `(11)` (p. 33): `Σ_{v ∈ 𝓛} ω(u_1(v), …, u_n(v)) P_C(v) p_{𝒉(v)} ≥ λ`. -/
def SysThreshold (ω : Fin G.n → ℚ) (lam : ℚ) (p : G.HTuple → ℝ) : Prop :=
  (lam : ℝ) ≤ ∑ v ∈ G.leaves, (∑ i, (ω i : ℝ) * G.util v i) * G.chanceProb v * p (G.histTuple v)

/-- Equation `(7)` (p. 32): `e_{I,a} = Σ_{v ∈ 𝓛} u_i(v) P_C(v) p_{𝒉(v)} 𝟙_{I,a}[v]`, where
`𝟙_{I,a}[v] = 1` iff `(I, a) ∈ 𝒉(v)`. -/
def SysEq7 (p : G.HTuple → ℝ) (e : Fin G.n → ℕ → ℕ → ℝ) : Prop :=
  ∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)),
    e i I.val a.val = ∑ v ∈ G.leaves,
      G.util v i * G.chanceProb v * p (G.histTuple v) * ind ((I.val, a.val) ∈ G.hist i v)

/-- Equation `(13)` (p. 37): `e_I = Σ_{v ∈ 𝓛} u_i(v) P_C(v) p_{𝒉(v)} 𝟙_I[v]`. -/
def SysEq13 (p : G.HTuple → ℝ) (e : Fin G.n → ℕ → ℝ) : Prop :=
  ∀ (i : Fin G.n) (I : Fin (G.numInfo i)),
    e i I.val = ∑ v ∈ G.leaves,
      G.util v i * G.chanceProb v * p (G.histTuple v) * ind (G.BelowInfo i I.val v)

/-! ### The five systems -/

/-- **`Sys(S)` for EFCE** (Appendix D.2, pp. 31–33): `(C1(S))`, `(C2(S))`, `(C3(S, 𝓡^EFCE))`
and Equations (7)–(11). The variables `d^{I,¬a}_{I'}` and `d^{I,¬a}_{I',a'}` are
`dI i I a I'` and `dA i I a I' a'`; (8) and (9) are imposed for `I ⪯ I'`, with
`h = h_i(I')·(I', a')`. -/
def SysEFCE (ω : Fin G.n → ℚ) (lam : ℚ) (S : Finset G.Prof) : Prop :=
  ∃ (x : G.Prof → ℝ) (p : G.HTuple → ℝ) (e : Fin G.n → ℕ → ℕ → ℝ)
    (dI : Fin G.n → ℕ → ℕ → ℕ → ℝ) (dA : Fin G.n → ℕ → ℕ → ℕ → ℕ → ℝ),
    G.SysC S G.relEFCE x p ∧ G.SysEq7 p e ∧
    -- (8)
    (∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val))
        (I' : Fin (G.numInfo i)) (a' : Fin (G.numAct i I'.val)), G.InfoPrec i I.val I'.val →
      dA i I.val a.val I'.val a'.val =
        ∑ v ∈ G.leaves, ind (G.hist i v = G.infoHist i I'.val ++ [(I'.val, a'.val)]) *
            G.util v i * G.chanceProb v * p (G.devEFCE v i I.val a.val) +
        ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = G.infoHist i I'.val ++ [(I'.val, a'.val)]) *
            dI i I.val a.val J.val) ∧
    -- (9)
    (∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val))
        (I' : Fin (G.numInfo i)) (a' : Fin (G.numAct i I'.val)), G.InfoPrec i I.val I'.val →
      dA i I.val a.val I'.val a'.val ≤ dI i I.val a.val I'.val) ∧
    -- (10)
    (∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a : Fin (G.numAct i I.val)),
      dI i I.val a.val I.val ≤ e i I.val a.val) ∧
    -- (11)
    G.SysThreshold ω lam p

/-- **`Sys(S)` for EFCCE** (Appendix E.1, p. 37): `(C1(S))`, `(C2(S))`, `(C3(S, 𝓡^EFCCE))` and
Equations (11), (13)–(16). The variables `d^I_{I'}` and `d^I_{(I',a')}` are `dI i I I'` and
`dA i I I' a'`. -/
def SysEFCCE (ω : Fin G.n → ℚ) (lam : ℚ) (S : Finset G.Prof) : Prop :=
  ∃ (x : G.Prof → ℝ) (p : G.HTuple → ℝ) (e : Fin G.n → ℕ → ℝ)
    (dI : Fin G.n → ℕ → ℕ → ℝ) (dA : Fin G.n → ℕ → ℕ → ℕ → ℝ),
    G.SysC S G.relEFCCE x p ∧ G.SysEq13 p e ∧
    -- (14)
    (∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (I' : Fin (G.numInfo i))
        (a' : Fin (G.numAct i I'.val)), G.InfoPrec i I.val I'.val →
      dA i I.val I'.val a'.val =
        ∑ v ∈ G.leaves, ind (G.hist i v = G.infoHist i I'.val ++ [(I'.val, a'.val)]) *
            G.util v i * G.chanceProb v * p (G.devEFCCE v i I.val) +
        ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = G.infoHist i I'.val ++ [(I'.val, a'.val)]) *
            dI i I.val J.val) ∧
    -- (15)
    (∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (I' : Fin (G.numInfo i))
        (a' : Fin (G.numAct i I'.val)), G.InfoPrec i I.val I'.val →
      dA i I.val I'.val a'.val ≤ dI i I.val I'.val) ∧
    -- (16)
    (∀ (i : Fin G.n) (I : Fin (G.numInfo i)), dI i I.val I.val ≤ e i I.val) ∧
    -- (11)
    G.SysThreshold ω lam p

/-- **`Sys(S)` for NFCCE** (Appendix E.2, p. 39): `(C1(S))`, `(C2(S))`, `(C3(S, 𝓡^NFCCE))` and
Equations (11), (17)–(20). The variables `e^i`, `d^i_h` (for `h` a prefix of some `h_i(v)`,
`v ∈ 𝓛`) and `d^i_{I'}` are `e i`, `dH i h` and `dI i I'`. -/
def SysNFCCE (ω : Fin G.n → ℚ) (lam : ℚ) (S : Finset G.Prof) : Prop :=
  ∃ (x : G.Prof → ℝ) (p : G.HTuple → ℝ) (e : Fin G.n → ℝ)
    (dH : Fin G.n → List (ℕ × ℕ) → ℝ) (dI : Fin G.n → ℕ → ℝ),
    G.SysC S G.relNFCCE x p ∧
    -- (17)
    (∀ i : Fin G.n, e i = ∑ v ∈ G.leaves, G.util v i * G.chanceProb v * p (G.histTuple v)) ∧
    -- (18)
    (∀ (i : Fin G.n) (h : List (ℕ × ℕ)), (∃ v ∈ G.leaves, h <+: G.hist i v) →
      dH i h =
        ∑ v ∈ G.leaves, ind (G.hist i v = h) * G.util v i * G.chanceProb v * p (G.devNFCCE v i) +
        ∑ J : Fin (G.numInfo i), ind (G.infoHist i J.val = h) * dI i J.val) ∧
    -- (19)
    (∀ (i : Fin G.n) (I' : Fin (G.numInfo i)) (a' : Fin (G.numAct i I'.val)),
      dH i (G.infoHist i I'.val ++ [(I'.val, a'.val)]) ≤ dI i I'.val) ∧
    -- (20)
    (∀ i : Fin G.n, dH i [] ≤ e i) ∧
    -- (11)
    G.SysThreshold ω lam p

/-- **`Sys(S)` for AFCE** (Appendix E.3, p. 41): `(C1(S))`, `(C2(S))`, `(C3(S, 𝓡^AFCE))` and
Equations (7), (11), (21), (22). The variable `d^{¬a}_{(I,a')}` is `dA i I a a'`. -/
def SysAFCE (ω : Fin G.n → ℚ) (lam : ℚ) (S : Finset G.Prof) : Prop :=
  ∃ (x : G.Prof → ℝ) (p : G.HTuple → ℝ) (e : Fin G.n → ℕ → ℕ → ℝ)
    (dA : Fin G.n → ℕ → ℕ → ℕ → ℝ),
    G.SysC S G.relAFCE x p ∧ G.SysEq7 p e ∧
    -- (21)
    (∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a a' : Fin (G.numAct i I.val)),
      dA i I.val a.val a'.val =
        ∑ v ∈ G.leaves, ind (G.infoHist i I.val ++ [(I.val, a'.val)] <+: G.hist i v) *
          G.util v i * G.chanceProb v * p (G.devAFCE v i I.val a.val)) ∧
    -- (22)
    (∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a a' : Fin (G.numAct i I.val)),
      dA i I.val a.val a'.val ≤ e i I.val a.val) ∧
    -- (11)
    G.SysThreshold ω lam p

/-- **`Sys(S)` for AFCCE** (Appendix E.4, pp. 42–43): `(C1(S))`, `(C2(S))`, `(C3(S, 𝓡^AFCCE))`
and Equations (11), (13), (23), (24). The variable `d_{(I,a')}` is `d i I a'`. -/
def SysAFCCE (ω : Fin G.n → ℚ) (lam : ℚ) (S : Finset G.Prof) : Prop :=
  ∃ (x : G.Prof → ℝ) (p : G.HTuple → ℝ) (e : Fin G.n → ℕ → ℝ) (d : Fin G.n → ℕ → ℕ → ℝ),
    G.SysC S G.relAFCCE x p ∧ G.SysEq13 p e ∧
    -- (23)
    (∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a' : Fin (G.numAct i I.val)),
      d i I.val a'.val =
        ∑ v ∈ G.leaves, ind (G.infoHist i I.val ++ [(I.val, a'.val)] <+: G.hist i v) *
          G.util v i * G.chanceProb v * p (G.devAFCCE v i I.val)) ∧
    -- (24)
    (∀ (i : Fin G.n) (I : Fin (G.numInfo i)) (a' : Fin (G.numAct i I.val)),
      d i I.val a'.val ≤ e i I.val) ∧
    -- (11)
    G.SysThreshold ω lam p

end EFG

end OptCorrEqEFG


