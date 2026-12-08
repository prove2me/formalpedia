-- Prove2me | Definitions.hex_51.hex_1d.Def_SmoothEntropyHT_Channels
-- name    : SmoothEntropyHT_Channels
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:51.691643+00:00
-- url     : https://prove2.me/theorems/511d24cc-d0ba-570d-83d6-bff77806381d
-- title:
--   Channels $W:X\to D(H_B)$, codes, $p_e$, $C^{(1)}_\varepsilon$, $\chi^*_\alpha$, $\chi^*_{\max,\varepsilon}$, the Holevo capacity, memoryless and averaged channels, $C$ and $C^*$
-- statement:
--   * A **channel** is any map $W:X\to D(H_B)$ from an arbitrary set $X$ to states on a finite-dimensional $H_B$; it need not be linear or CPTP (p. 9).
--   * A **code** $C=(M,\phi,\Pi)$: $M\in\{1,2,\dots\}$ messages, an encoding $\phi:\{1,\dots,M\}\to X$ and a decoding POVM $\Pi_1,\dots,\Pi_M\ge0$, $\sum_m\Pi_m=I$ (p. 9). Its **average error** is $p_e(C,W)=\frac1M\sum_i[1-\operatorname{Tr}W(\phi(i))\Pi_i]$ (23).
--   * **Definition 16.** $C^{(1)}_\varepsilon(W)=\sup\{\log M:\exists C=(M,\phi,\Pi),\ p_e(C,W)\le\varepsilon\}$ (24).
--   * $P_f(X)$: finitely supported probability distributions. $\rho_{XB}(p)=\sum_xp(x)|x\rangle\langle x|\otimes W(x)$ (27), $\rho_X(p)=\sum_xp(x)|x\rangle\langle x|$, $\rho_B(p)=\sum_xp(x)W(x)$.
--   * (25)–(26): $\chi_\alpha(W,p)=\inf_{\sigma_B}D_\alpha(\rho_{XB}(p)\|\rho_X(p)\otimes\sigma_B)$, $\chi^*_\alpha(W)=\sup_p\chi_\alpha(W,p)$; $\chi_{\max,\varepsilon}$, $\chi^*_{\max,\varepsilon}$ likewise with $D^\varepsilon_{\max}$; the Holevo quantity $\chi(W,p)=D(\rho_{XB}(p)\|\rho_X(p)\otimes\rho_B(p))$ and the **Holevo capacity** $\chi^*(W)=\sup_{p\in P_f(X)}\chi(W,p)$ (28). Also $D^\varepsilon_{\max}(\rho_{XB}(p)\|\rho_X(p)\otimes\rho_B(p))$ (Proposition 23) and the mixture $\sum_i\gamma_iW_i$ of channels.
--   * Sec. V: for a sequence of channels $W^{(n)}:X^{(n)}\to D(H^{(n)}_B)$ and code sequences $\{C^{(n)}\}_{n\ge1}$, the rate is $\liminf_n\frac1n\log M^{(n)}$; the **capacity** $C(\mathbf W)$ is the supremum of the rates of code sequences with $p_e\to0$; the **strong converse capacity** $C^*(\mathbf W)$ is the infimum of the $R$ such that every code sequence of rate $\ge R$ has $p_e\to1$. **Memoryless:** $W^{\otimes n}(x_1,\dots,x_n)=W(x_1)\otimes\dots\otimes W(x_n)$ (40). **Averaged:** $W^{(n)}=\sum_{i=1}^K\gamma_iW_i^{\otimes n}$ (46).
--
--   **Formalization Note** $X$ is an arbitrary type (no finiteness). The classical register of $\rho_{XB}(p)$ is spanned by $|x\rangle$ for $x$ in the finite support of $p$: the basis vectors with $p(x)=0$ do not enter (27), and $D_{\max}$, $D^\varepsilon_{\max}$, $D$, $D_\alpha$ of $\rho_{XB}(p)$ against $\rho_X(p)\otimes\sigma_B$ do not depend on this embedding. All capacities are in `EReal` ($\sup\emptyset=-\infty$, $\inf\emptyset=+\infty$); $C^*$ ranges over real $R$. A code sequence is indexed by $k\in\mathbb N$ with `C k` the code for $n=k+1$ uses (the paper's $n$ starts at $1$). (28) prints $\sup_{p\in M_f(X)}$, a misprint for $P_f(X)$ of (25); Sec. V prints $X^n$ and $B(H_B^{\otimes n})$ in the general sequence setting, read as $X^{(n)}$, $B(H^{(n)}_B)$ (they coincide for memoryless and averaged channels). No published capacity definition is reused: they take CPTP maps on finite alphabets, while the paper's channel is any map on an arbitrary set.
-- source:
--   Datta, Mosonyi, Hsieh, Brandão, A smooth entropy approach to quantum hypothesis testing and the classical capacity of quantum channels, arXiv:1106.3089v4, Sec. IV, Eqs. (23)–(28) and Definition 16, pp. 9–10; Sec. V, Eqs. (39)–(40), (46), pp. 13–15

import Mathlib
import Definitions.hex_49.hex_f4.Def_SmoothEntropyHT_Divergences

open Matrix Filter Topology
open scoped ComplexOrder Kronecker

namespace SmoothEntropyHT

/-!
# Channels, codes, one-shot capacity, divergence capacities, asymptotic capacities

Datta, Mosonyi, Hsieh, Brandão, arXiv:1106.3089v4, Sec. IV (pp. 9–10, Eqs. (23)–(28),
Definition 16) and Sec. V (pp. 13–15, Eqs. (39)–(40), (46)).

A channel is any map `W : X → D(H_B)` from an arbitrary set `X` (no cardinality or structure) to
density operators on a finite-dimensional `H_B = ℂ^b`; it need not be linear or CPTP (p. 9).
All capacities take values in `EReal` (`sup ∅ = −∞`, `inf ∅ = +∞`), so no junk value of `ℝ`'s
`sSup`/`sInf` enters a statement.
-/

variable {X : Type} {b : Type} [Fintype b] [DecidableEq b]

/-- p. 9: a channel `W : X → D(H_B)`: every output `W x` is a density operator. -/
def IsChannel (W : X → Matrix b b ℂ) : Prop :=
  ∀ x, IsDensity (W x)

/-- p. 9: a code `C = (M, ϕ, Π)`: a number of messages `M ∈ ℕ = {1, 2, …}`, an encoding
`ϕ : {1, …, M} → X` (codewords need not be distinct) and a decoding POVM `Π₁, …, Π_M ≥ 0` on
`H_B` with `Σ_m Π_m = I`. -/
structure Code (X b : Type) [Fintype b] [DecidableEq b] where
  /-- the number of messages -/
  M : ℕ
  one_le_M : 1 ≤ M
  /-- the encoding `ϕ` -/
  enc : Fin M → X
  /-- the decoding POVM `Π` -/
  dec : Fin M → Matrix b b ℂ
  dec_psd : ∀ m, (dec m).PosSemidef
  dec_sum : ∑ m, dec m = 1

/-- Eq. (23): the average error probability `p_e(C, W) = (1/M) Σ_i [1 − Tr W(ϕ(i)) Π_i]`. -/
noncomputable def avgErr (C : Code X b) (W : X → Matrix b b ℂ) : ℝ :=
  (C.M : ℝ)⁻¹ * ∑ i, (1 - rtr (W (C.enc i) * C.dec i))

/-- Definition 16, Eq. (24): the one-shot `ε`-error capacity
`C^{(1)}_ε(W) = sup {log M : ∃ C = (M, ϕ, Π), p_e(C, W) ≤ ε}` (base 2, in `EReal`). -/
noncomputable def oneShotCap (ε : ℝ) (W : X → Matrix b b ℂ) : EReal :=
  sSup {x : EReal | ∃ C : Code X b, avgErr C W ≤ ε ∧ x = ((Real.logb 2 C.M : ℝ) : EReal)}

/-- p. 10: `P_f(X)`, the finitely supported probability distributions on `X`. -/
structure FinDist (X : Type) where
  /-- the distribution, as a finitely supported function -/
  p : X →₀ ℝ
  nonneg : ∀ x, 0 ≤ p x
  sum_one : ∑ x ∈ p.support, p x = 1

/-- The (finite) support of `p ∈ P_f(X)`, which indexes the classical register `H_X` of
`ρ_{XB}(p)` (the orthonormal vectors `|x⟩` with `p(x) = 0` do not enter (27)). -/
abbrev FinDist.supp (p : FinDist X) : Type := {x : X // x ∈ p.p.support}

noncomputable instance (p : FinDist X) : DecidableEq p.supp := Classical.decEq _

/-- Eq. (27): `ρ_{XB}(p) = Σ_x p(x) |x⟩⟨x| ⊗ W(x)`, on `H_X ⊗ H_B` with `H_X` spanned by the
orthonormal `|x⟩`, `x` in the support of `p`. -/
noncomputable def rhoXB (W : X → Matrix b b ℂ) (p : FinDist X) :
    Matrix (p.supp × b) (p.supp × b) ℂ :=
  cqOp (fun x : p.supp => p.p x) (fun x => W x)

/-- p. 10: `ρ_X(p) = Tr_B ρ_{XB}(p) = Σ_x p(x) |x⟩⟨x|`. -/
noncomputable def rhoX (p : FinDist X) : Matrix p.supp p.supp ℂ :=
  Matrix.diagonal (fun x => ((p.p x : ℝ) : ℂ))

/-- `ρ_B(p) = Tr_X ρ_{XB}(p) = Σ_x p(x) W(x)`. -/
noncomputable def rhoB (W : X → Matrix b b ℂ) (p : FinDist X) : Matrix b b ℂ :=
  ∑ x : p.supp, ((p.p x : ℝ) : ℂ) • W x

/-- Eq. (26) with `M = D_α`: `χ_α(W, p) = inf_{σ_B ∈ D(H_B)} D_α(ρ_{XB}(p) ‖ ρ_X(p) ⊗ σ_B)`. -/
noncomputable def chiAlpha (α : ℝ) (W : X → Matrix b b ℂ) (p : FinDist X) : EReal :=
  sInf {v : EReal | ∃ σ : Matrix b b ℂ, IsDensity σ ∧ v = renyiRelEnt α (rhoXB W p) (rhoX p ⊗ₖ σ)}

/-- Eq. (25) with `M = D_α`: the `α`-capacity `χ*_α(W) = sup_{p ∈ P_f(X)} χ_α(W, p)`. -/
noncomputable def chiAlphaStar (α : ℝ) (W : X → Matrix b b ℂ) : EReal :=
  ⨆ p : FinDist X, chiAlpha α W p

/-- Eq. (26) with `M = D^ε_max`:
`χ_{max,ε}(W, p) = inf_{σ_B ∈ D(H_B)} D^ε_max(ρ_{XB}(p) ‖ ρ_X(p) ⊗ σ_B)`. -/
noncomputable def chiMax (ε : ℝ) (W : X → Matrix b b ℂ) (p : FinDist X) : EReal :=
  sInf {v : EReal | ∃ σ : Matrix b b ℂ, IsDensity σ ∧ v = Dsmooth ε (rhoXB W p) (rhoX p ⊗ₖ σ)}

/-- Eq. (25) with `M = D^ε_max`: the `ε`-max capacity `χ*_{max,ε}(W) = sup_p χ_{max,ε}(W, p)`. -/
noncomputable def chiMaxStar (ε : ℝ) (W : X → Matrix b b ℂ) : EReal :=
  ⨆ p : FinDist X, chiMax ε W p

/-- The smoothed max-information of `ρ_{XB}(p)` against the fixed product `ρ_X(p) ⊗ ρ_B(p)`,
`D^ε_max(ρ_{XB}(p) ‖ ρ_X(p) ⊗ ρ_B(p))` (Proposition 23, Eq. (33)). -/
noncomputable def chiMaxProd (ε : ℝ) (W : X → Matrix b b ℂ) (p : FinDist X) : EReal :=
  Dsmooth ε (rhoXB W p) (rhoX p ⊗ₖ rhoB W p)

/-- The Holevo quantity `χ(W, p) = D(ρ_{XB}(p) ‖ ρ_X(p) ⊗ ρ_B(p))` (Eq. (28), Sec. V B). -/
noncomputable def holevoChi (W : X → Matrix b b ℂ) (p : FinDist X) : EReal :=
  relEnt (rhoXB W p) (rhoX p ⊗ₖ rhoB W p)

/-- Eq. (28): the Holevo capacity `χ*(W) = sup_{p ∈ P_f(X)} D(ρ_{XB}(p) ‖ ρ_X(p) ⊗ ρ_B(p))`
(the page prints `M_f(X)`; the distributions are `P_f(X)` as in (25)). -/
noncomputable def holevoCap (W : X → Matrix b b ℂ) : EReal :=
  ⨆ p : FinDist X, holevoChi W p

/-- The channel `Σ_i γ_i W_i : x ↦ Σ_i γ_i W_i(x)` (Lemma 18, Corollary 21). -/
noncomputable def mixChannel {r : ℕ} (γ : Fin r → ℝ) (W : Fin r → X → Matrix b b ℂ) :
    X → Matrix b b ℂ :=
  fun x => ∑ i, ((γ i : ℝ) : ℂ) • W i x

/-- Eq. (40): the memoryless extension `W^{⊗n}(x₁, …, xₙ) = W(x₁) ⊗ … ⊗ W(xₙ)` on
`X^n → D(H_B^{⊗n})`. -/
def memoryless (W : X → Matrix b b ℂ) (n : ℕ) :
    (Fin n → X) → Matrix (Fin n → b) (Fin n → b) ℂ :=
  fun xs i j => ∏ k, W (xs k) (i k) (j k)

/-- Eq. (46): the averaged channel `W^{(n)} = Σ_{i=1}^K γ_i W_i^{⊗n}`. -/
noncomputable def averaged {K : ℕ} (γ : Fin K → ℝ) (W : Fin K → X → Matrix b b ℂ) (n : ℕ) :
    (Fin n → X) → Matrix (Fin n → b) (Fin n → b) ℂ :=
  fun xs => ∑ i, ((γ i : ℝ) : ℂ) • memoryless (W i) n xs

section Sequences

variable {Xs : ℕ → Type} {Bs : ℕ → Type} [∀ n, Fintype (Bs n)] [∀ n, DecidableEq (Bs n)]

/-- p. 13: a sequence of codes `{C^{(n)}}_{n ≥ 1}` for a sequence of channels
`W^{(n)} : X^{(n)} → D(H_B^{(n)})`; `C k` is the code for `n = k + 1` channel uses (the paper's
`n ∈ ℕ` starts at `1`). -/
abbrev CodeSeq (Xs Bs : ℕ → Type) [∀ n, Fintype (Bs n)] [∀ n, DecidableEq (Bs n)] : Type :=
  ∀ k : ℕ, Code (Xs (k + 1)) (Bs (k + 1))

/-- p. 13: the rate `liminf_n (1/n) log |C^{(n)}|` of a code sequence, in `EReal`. -/
noncomputable def codeRate (C : CodeSeq Xs Bs) : EReal :=
  liminf (fun k : ℕ => ((Real.logb 2 (C k).M / ((k : ℝ) + 1) : ℝ) : EReal)) atTop

/-- p. 13: `R` is an achievable rate when some code sequence of rate `R` has
`p_e(C^{(n)}, W^{(n)}) → 0`; the capacity `C(W)` is the supremum of the achievable rates. -/
noncomputable def capacity (W : ∀ n, Xs n → Matrix (Bs n) (Bs n) ℂ) : EReal :=
  sSup {R : EReal | ∃ C : CodeSeq Xs Bs,
    Tendsto (fun k => avgErr (C k) (W (k + 1))) atTop (𝓝 0) ∧ R = codeRate C}

/-- p. 13: the strong converse capacity `C*(W)`, the infimum (in `EReal`, `inf ∅ = +∞`) of the
real `R` such that every code sequence of rate `≥ R` has `p_e(C^{(n)}, W^{(n)}) → 1`. -/
noncomputable def strongConverseCap (W : ∀ n, Xs n → Matrix (Bs n) (Bs n) ℂ) : EReal :=
  sInf {x : EReal | ∃ R : ℝ, x = (R : EReal) ∧ ∀ C : CodeSeq Xs Bs, (R : EReal) ≤ codeRate C →
    Tendsto (fun k => avgErr (C k) (W (k + 1))) atTop (𝓝 1)}

end Sequences

/-- Sec. V A: the capacity `C(W)` of the memoryless channel `{W^{⊗n}}` (product-state encoding). -/
noncomputable def memorylessCap (W : X → Matrix b b ℂ) : EReal :=
  capacity (Xs := fun n => Fin n → X) (Bs := fun n => Fin n → b) (memoryless W)

/-- Sec. V A: the strong converse capacity `C*(W)` of the memoryless channel `{W^{⊗n}}`. -/
noncomputable def memorylessSCCap (W : X → Matrix b b ℂ) : EReal :=
  strongConverseCap (Xs := fun n => Fin n → X) (Bs := fun n => Fin n → b) (memoryless W)

/-- Sec. V B: the strong converse capacity `C*(W)` of the averaged channel
`W^{(n)} = Σ_i γ_i W_i^{⊗n}` (46). -/
noncomputable def averagedSCCap {K : ℕ} (γ : Fin K → ℝ) (W : Fin K → X → Matrix b b ℂ) : EReal :=
  strongConverseCap (Xs := fun n => Fin n → X) (Bs := fun n => Fin n → b) (averaged γ W)

end SmoothEntropyHT


