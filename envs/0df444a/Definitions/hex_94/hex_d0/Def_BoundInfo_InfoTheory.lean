-- Prove2me | Definitions.hex_94.hex_d0.Def_BoundInfo_InfoTheory
-- name    : BoundInfo_InfoTheory
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:23:41.038071+00:00
-- url     : https://prove2.me/theorems/94d0d797-46f7-51d4-ab2a-0f53c32ecce9
-- title:
--   Finite laws, channels, entropy, (conditional) mutual information, $\mathrm{BEC}_\epsilon$, $\mathrm{BSC}_\delta$, the less-noisy order and the intrinsic information $I(X;Y{\downarrow}Z)$
-- statement:
--   All alphabets are finite and logarithms are base two (Appendix A, p. 8). A random variable is represented by its law, a nonnegative real function on a finite type summing to one (`IsLaw`); a pair or triple by its joint law on the product type. A **channel** $T\to Z$ is a stochastic matrix $W(t,z)=P(Z=z\mid T=t)$ (`IsChannel`).
--
--   - $H(p)=-\sum_a p(a)\log_2p(a)$ with $0\log0=0$; $I(A;B)=H(A)+H(B)-H(AB)$; $I(A;B\mid C)=H(AC)+H(BC)-H(ABC)-H(C)$.
--   - $A\perp\!\!\!\perp B\mid C$: $P(a,b,c)P(c)=P(a,c)P(b,c)$ for all $a,b,c$ — every nonzero slice $M_c(a,b)=P(a,b,c)$ is rank one (p. 8).
--   - Pushing $(U,T)$ through a channel, processing Eve's $Z$ of a source by $\kappa:Z\to W$ (slices $N_w=\sum_z\kappa(z,w)M_z$, (E.5)), the source $P_{XY}\cdot W$ with Eve's channel $W:X\times Y\to Z$, composition and memoryless products $W^{\otimes n}$ of channels, deterministic channels.
--   - $\mathrm{BEC}_\epsilon$ outputs its input with probability $1-\epsilon$ and $\perp$ (`none`) otherwise; $\mathrm{BSC}_\delta$ flips its input bit with probability $\delta$ (p. 8).
--   - **Less-noisy order** (Definition B.1): $P_{Z|T}\succeq_{\rm ln}P_{J|T}$ iff $I(U;Z)\ge I(U;J)$ for every finite $U$ and every law $P_{UT}$, the outputs generated through the respective channels.
--   - **Intrinsic information** (Eq. (2)): $I(X;Y{\downarrow}Z)=\inf_{Z\to\bar Z}I(X;Y\mid\bar Z)$, the infimum over channels from $Z$ to every finite alphabet.
--
--   **Formalization Note** Information quantities act on raw functions `α → ℝ`, not on the published `WildeQIT.FinDist`: the protocol laws of the secret-key rate and of the formation cost are sums over transcripts that are not bundled distributions, and the parameter families are laws only on their parameter ranges. $U$ in the less-noisy order and the output alphabets of $I{\downarrow}$ range over `Fin k`, every `k`. $I{\downarrow}$ is an `EReal` infimum (the true infimum; no junk value).
-- source:
--   Pauwels, Gisin, Renner, arXiv:2607.25838v2, Eq. (2), p. 2; Appendix A, p. 8; Definition B.1, p. 8

import Mathlib

set_option autoImplicit false

open Classical

noncomputable section

/-!
Finite-alphabet information theory for Pauwels, Gisin and Renner, *Bipartite Bound Information
Exists*, arXiv:2607.25838v2: laws, channels, entropy, (conditional) mutual information and
conditional independence (Appendix A, p. 8: "All alphabets are finite and logarithms are base
two"; slices (A.1)), BEC_ϵ and BSC_δ (Appendix B, p. 8), the less-noisy order (Definition B.1,
p. 8) and the intrinsic information (Eq. (2), p. 2).

A random variable is represented by its law, a function `α → ℝ` on a finite type; a pair or
triple by a function on the product type (`α × β × γ` is `α × (β × γ)`). A channel `T → Z` is a
stochastic matrix `W : T → Z → ℝ`, `W t z = P(Z = z | T = t)`.
-/

namespace BoundInfo

/-- `p` is a probability law on the finite type `α`: nonnegative, summing to one. -/
def IsLaw {α : Type*} [Fintype α] (p : α → ℝ) : Prop :=
  (∀ a, 0 ≤ p a) ∧ ∑ a, p a = 1

/-- `W` is a channel (stochastic matrix) from `α` to the finite type `β`: every row
`W a · = P(· | a)` is a probability law. -/
def IsChannel {α β : Type*} [Fintype β] (W : α → β → ℝ) : Prop :=
  ∀ a, (∀ b, 0 ≤ W a b) ∧ ∑ b, W a b = 1

/-- Shannon entropy in bits, `H(p) = −∑ₐ p(a) log₂ p(a)`, with `0 log 0 = 0`
(`Real.negMulLog t = −t log t`, natural log, divided by `log 2`). -/
def entropy {α : Type*} [Fintype α] (p : α → ℝ) : ℝ :=
  ∑ a, Real.negMulLog (p a) / Real.log 2

/-- Mutual information `I(A;B) = H(A) + H(B) − H(AB)` (bits) of a joint law on `α × β`. -/
def mutualInfo {α β : Type*} [Fintype α] [Fintype β] (p : α × β → ℝ) : ℝ :=
  entropy (fun a => ∑ b, p (a, b)) + entropy (fun b => ∑ a, p (a, b)) - entropy p

/-- Conditional mutual information
`I(A;B|C) = H(AC) + H(BC) − H(ABC) − H(C)` (bits) of a joint law on `α × β × γ`. -/
def condMutualInfo {α β γ : Type*} [Fintype α] [Fintype β] [Fintype γ] (p : α × β × γ → ℝ) : ℝ :=
  entropy (fun ac : α × γ => ∑ b, p (ac.1, b, ac.2)) +
    entropy (fun bc : β × γ => ∑ a, p (a, bc.1, bc.2)) - entropy p -
    entropy (fun c : γ => ∑ a, ∑ b, p (a, b, c))

/-- Conditional independence `A ⊥⊥ B | C` for a joint law on `α × β × γ`:
`P(a,b,c) P(c) = P(a,c) P(b,c)` for all `a, b, c`. Equivalently every nonzero slice
`M_c(a,b) = P(a,b,c)` is a product (rank-one) matrix (Appendix A, p. 8). -/
def CondIndep {α β γ : Type*} [Fintype α] [Fintype β] (p : α × β × γ → ℝ) : Prop :=
  ∀ a b c, p (a, b, c) * (∑ a', ∑ b', p (a', b', c)) = (∑ b', p (a, b', c)) * (∑ a', p (a', b, c))

/-- Joint law of `(U, Z)` when `Z` is produced from `T` by the channel `W` and `(U, T)` has
joint law `p`: `P(u, z) = ∑ₜ p(u, t) W(t, z)` (so `U − T − Z` is a Markov chain). -/
def pushChannel {U T Z : Type*} [Fintype T] (p : U × T → ℝ) (W : T → Z → ℝ) : U × Z → ℝ :=
  fun uz => ∑ t, p (uz.1, t) * W t uz.2

/-- Processing Eve's variable of a source `P_{XYZ}` by a channel `κ : Z → W`:
the law of `(X, Y, W)`, `P(x, y, w) = ∑_z P(x, y, z) κ(z, w)`. Its slices are
`N_w = ∑_z κ(z, w) M_z` (Eq. (E.5), p. 12). -/
def degrade {X Y Z W : Type*} [Fintype Z] (P : X × Y × Z → ℝ) (κ : Z → W → ℝ) :
    X × Y × W → ℝ :=
  fun p => ∑ z, P (p.1, p.2.1, z) * κ z p.2.2

/-- The source with honest marginal `pXY` and Eve's channel `W : X × Y → Z`:
`P(x, y, z) = pXY(x, y) W((x, y), z)`. -/
def withEve {X Y Z : Type*} (pXY : X × Y → ℝ) (W : X × Y → Z → ℝ) : X × Y × Z → ℝ :=
  fun p => pXY (p.1, p.2.1) * W (p.1, p.2.1) p.2.2

/-- Composition of channels `T → L → Z`: `(V ∘ W)(t, z) = ∑ₗ W(t, l) V(l, z)`. -/
def compose {T L Z : Type*} [Fintype L] (W : T → L → ℝ) (V : L → Z → ℝ) : T → Z → ℝ :=
  fun t z => ∑ l, W t l * V l z

/-- The memoryless product channel `W^{⊗n}` from `T^n` to `Z^n`:
`P(zⁿ | tⁿ) = ∏ᵢ W(tᵢ, zᵢ)`. -/
def prodChannel {T Z : Type*} (n : ℕ) (W : T → Z → ℝ) : (Fin n → T) → (Fin n → Z) → ℝ :=
  fun t z => ∏ i, W (t i) (z i)

/-- The deterministic channel of a function `f : T → Z`, `P(z | t) = 1` iff `z = f t`. -/
def detChannel {T Z : Type*} (f : T → Z) : T → Z → ℝ :=
  fun t z => if f t = z then 1 else 0

/-- The erasure channel `BEC_ϵ` (Appendix B, p. 8): it outputs its input `l` with probability
`1 − ϵ` and the erasure symbol `⊥` (`none`) with probability `ϵ`. -/
def bec {L : Type*} (ε : ℝ) : L → Option L → ℝ :=
  fun l o => match o with
    | none => ε
    | some l' => if l' = l then 1 - ε else 0

/-- The binary symmetric channel `BSC_δ` on `{0,1}` (Appendix B, p. 8): it flips its input bit
with probability `δ`, `J = L ⊕ N` with `N ∼ Bern(δ)`. -/
def bsc (δ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun l j => if j = l then 1 - δ else δ

/-- The less-noisy order `P_{Z|T} ⪰ln P_{J|T}` (Definition B.1, p. 8):
`I(U;Z) ≥ I(U;J)` for every finite `U` (here `Fin k`, every `k`), every law `P_{UT}`, with the
outputs generated from `T` through the respective channels. -/
def LessNoisy {T Z J : Type*} [Fintype T] [Fintype Z] [Fintype J]
    (WZ : T → Z → ℝ) (WJ : T → J → ℝ) : Prop :=
  ∀ (k : ℕ) (p : Fin k × T → ℝ), IsLaw p →
    mutualInfo (pushChannel p WJ) ≤ mutualInfo (pushChannel p WZ)

/-- The intrinsic information `I(X;Y↓Z) = inf_{Z → Z̄} I(X;Y|Z̄)` (Eq. (2), p. 2): the infimum,
over all channels `κ` from `Z` to every finite output alphabet (`Fin k`, every `k`), of the
conditional mutual information of `(X, Y, Z̄)`. Valued in `EReal`, where `⨅` is the true
infimum. -/
def intrinsicInfo {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z] (P : X × Y × Z → ℝ) :
    EReal :=
  ⨅ (k : ℕ) (κ : Z → Fin k → ℝ) (_ : IsChannel κ), ((condMutualInfo (degrade P κ) : ℝ) : EReal)

end BoundInfo


