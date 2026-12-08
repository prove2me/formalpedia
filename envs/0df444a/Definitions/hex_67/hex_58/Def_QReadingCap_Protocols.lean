-- Prove2me | Definitions.hex_67.hex_58.Def_QReadingCap_Protocols
-- name    : QReadingCap_Protocols
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:03:42.358478+00:00
-- url     : https://prove2.me/theorems/67588f1f-ac76-5c4a-a960-b42f5bd52e39
-- title:
--   Adaptive and non-adaptive reading protocols; reading capacity $C$, strong converse capacity $\tilde C$, non-adaptive and zero-error capacities
-- statement:
--   - **Adaptive strategy** (p. 5, Fig. 1): a transmitter state $\rho_{RB'}$, adaptive channels $A^k:RB\to RB'$ (Kraus channels) and a final POVM $\{\Lambda^{\hat m}\}$ on $RB$. The state entering call $k+1$ is $\rho$ for $k=0$ and $A^k\big((\mathrm{id}_R\otimes N^{x_k})(\cdot)\big)$ of the previous one; after $n$ calls the output is $(\mathrm{id}_R\otimes N^{x_n})(\cdot)$, and $P_J(\hat m|x^n)=\operatorname{Tr}[\Lambda^{\hat m}\,\cdot\,]$.
--   - **Protocol** (Definition 6): an encoding $m\mapsto x^n(m)$ (any function) and a strategy; success probability $\frac1{|M|}\sum_mP_J(m|x^n(m))$ (IV.2).
--   - **Non-adaptive strategy** (p. 5): a state on $RB'^n$, the channels in parallel, a POVM on $RB^n$.
--   - `HasCode R N n m s`: a valid protocol with register $R$, $n\ge1$ calls, $m\ge1$ messages and success probability $\ge s$. Adaptive codes use registers $\mathbb C^d$ of every $d$; non-adaptive codes an idler $\mathbb C^d$ of every $d$. For cells on systems of arbitrary dimension (Theorem 1), `codesAdaptiveSep` also allows the separable register $\ell^2(\mathbb N)$, and `strongConverseReadingCapacitySep` is $\tilde C$ for these codes.
--   - **Achievable rate** (Def. 7): for every $\varepsilon\in(0,1]$, $\delta>0$ and all large $n$ there is a code with rate $\frac1n\log_2m\ge R-\delta$ and success $\ge1-\varepsilon$. $C$ = supremum of achievable rates (Def. 8).
--   - **Strong converse rate** (Def. 9): for every $\varepsilon\in[0,1)$, $\delta>0$ and all large $n$ every code with success $\ge1-\varepsilon$ has rate $<R+\delta$. $\tilde C$ = infimum of strong converse rates (Def. 10).
--   - **Zero-error capacity** (Defs. 14–15): the supremum of $\frac1n\log_2m$ over codes with success probability $1$; adaptive ($Z$) and non-adaptive versions.
--
--   **Formalization Note** One register $R$ serves every round (smaller registers embed in it). Capacities are $\sup$/$\inf$ in $\overline{\mathbb R}$, so no strong converse rate gives $\tilde C=+\infty$. An "$(n,R\mp\delta,\varepsilon)$ code" is read as rate at least $R\mp\delta$.
-- source:
--   Das, Wilde, Quantum reading capacity: General definition and bounds, arXiv:1703.03706v3, Section IV (pp. 5–6, (IV.1)–(IV.3), Definitions 6–10), Section V-B (p. 9) and Section VII (p. 15, Definitions 14–15)

import Mathlib
import Definitions.hex_ee.hex_69.Def_QReadingCap_Operators

/-!
Das, Wilde, *Quantum reading capacity: General definition and bounds*, arXiv:1703.03706v3,
Section IV (pp. 5–6, Fig. 1, (IV.1)–(IV.3), Definitions 6–10), Section V-B (p. 9, non-adaptive
strategies) and Section VII (p. 15, Definitions 14–15): adaptive and non-adaptive reading
strategies, reading protocols, their success probability, achievable and strong converse rates,
the reading capacity `C`, the strong converse reading capacity `C̃`, the non-adaptive reading
capacity and the zero-error reading capacities.

**Adaptive strategy** (p. 5): a transmitter state `ρ_{R₁B'₁}`, adaptive channels
`A^i : R_iB_i → R_{i+1}B'_{i+1}` and a final POVM `{Λ^m̂}` on `R_nB_n`. Here every memory register
`R_i` is the same system `R`; a strategy with registers of different sizes is the special case in
which each register is embedded in a common `R`. Adaptive channel `A k` is the paper's `A^{k+1}`
(used after call `k+1`); channels `A k` with `k ≥ n − 1` are not used.

**Protocol** (Definition 6): an encoding `m ↦ xⁿ(m)` (any function, not necessarily injective) and
an adaptive strategy; its average success probability is
`(1/|M|) ∑_m Tr[Λ^m (N^{x_n(m)} ∘ A^{n−1} ∘ ⋯ ∘ A^1 ∘ N^{x_1(m)})(ρ)]`, every `N^{x_i}` acting on
`B'_i` with the identity on the register.

**Rates** (Definitions 7–10): `codes n m s` means that there is a protocol with `n ≥ 1` calls,
`m ≥ 1` messages and success probability at least `s`; its rate is `(1/n) log₂ m`. An
"`(n, R ∓ δ, ε)` code" is read as a protocol of rate at least `R ∓ δ` and success probability at
least `1 − ε`. Capacities are extended reals: `sSup`/`sInf` of the rate sets in `EReal`, so an
empty set of strong converse rates gives `C̃ = +∞`.
-/

open scoped Matrix ComplexOrder

noncomputable section

namespace QReadingCap

attribute [local instance] Classical.propDecidable

/-- An adaptive reading strategy with register `R`, channel input `B'`, channel output `B` and
message (outcome) set `M` (Section IV, p. 5, Fig. 1). -/
structure Strategy (R β' β M : Type) where
  /-- The transmitter state `ρ_{R₁B'₁}`. -/
  ρ : Matrix (R × β') (R × β') ℂ
  /-- `A k` is the adaptive channel `A^{k+1} : R B → R B'` applied after call `k + 1`. -/
  A : ℕ → Matrix (R × β) (R × β) ℂ → Matrix (R × β') (R × β') ℂ
  /-- The final measurement `{Λ^m̂}_{m̂ ∈ M}` on `R_n B_n`. -/
  Λ : M → Matrix (R × β) (R × β) ℂ

/-- A valid strategy: a state, quantum channels (Kraus families) and a POVM. -/
def Strategy.IsValid {R β' β M : Type} [Fintype M] (S : Strategy R β' β M) : Prop :=
  IsState S.ρ ∧ (∀ k, IsKrausChannel (S.A k)) ∧ IsPOVM S.Λ

/-- The state of `R B'` that enters call `k + 1` after the first `k` calls of the channel
sequence `x : Fin k → X`: `ρ` for `k = 0`, and `A^k((id_R ⊗ N^{x_k})(previous))` afterwards. -/
def preState {R β' β M χ : Type} (S : Strategy R β' β M) (N : Cell χ β' β) :
    (k : ℕ) → (Fin k → χ) → Matrix (R × β') (R × β') ℂ
  | 0, _ => S.ρ
  | k + 1, x => S.A k (ampl (N (x (Fin.last k))) (preState S N k (fun i => x i.castSucc)))

/-- The final state of `R_n B_n` after the `n` calls `N^{x_1}, …, N^{x_n}` (for `n ≥ 1`;
the value at `n = 0` is never used). -/
def finalState {R β' β M χ : Type} (S : Strategy R β' β M) (N : Cell χ β' β) :
    (n : ℕ) → (Fin n → χ) → Matrix (R × β) (R × β) ℂ
  | 0, _ => 0
  | k + 1, x => ampl (N (x (Fin.last k))) (preState S N k (fun i => x i.castSucc))

/-- Output distribution `P_J(m̂ | xⁿ) = Tr[Λ^m̂ (N^{x_n} ∘ A^{n−1} ∘ ⋯ ∘ N^{x_1})(ρ)]`. -/
def outProb {R β' β M χ : Type} (S : Strategy R β' β M) (N : Cell χ β' β) {n : ℕ}
    (x : Fin n → χ) (m : M) : ℝ :=
  (trProd (S.Λ m) (finalState S N n x)).re

/-- Average success probability `1 − p_err` of the protocol (encoding `enc`, strategy `S`),
Eq. (IV.2). -/
def succProb {R β' β M χ : Type} [Fintype M] (S : Strategy R β' β M) (N : Cell χ β' β) {n : ℕ}
    (enc : M → Fin n → χ) : ℝ :=
  (Fintype.card M : ℝ)⁻¹ * ∑ m, outProb S N (enc m) m

/-- There is a reading protocol for the cell `N` with register `R`, `n ≥ 1` calls, `m ≥ 1` messages
(`M = Fin m`) and average success probability at least `s`. -/
def HasCode {χ β' β : Type} (R : Type) (N : Cell χ β' β) (n m : ℕ) (s : ℝ) : Prop :=
  1 ≤ n ∧ 1 ≤ m ∧ ∃ S : Strategy R β' β (Fin m), S.IsValid ∧
    ∃ enc : Fin m → Fin n → χ, s ≤ succProb S N enc

/-- Adaptive reading protocols with finite-dimensional registers of every dimension. -/
def codesAdaptive {χ β' β : Type} (N : Cell χ β' β) (n m : ℕ) (s : ℝ) : Prop :=
  ∃ d : ℕ, HasCode (Fin d) N n m s

/-- Adaptive reading protocols for a cell on systems of arbitrary (possibly infinite) dimension:
the reader's register is finite-dimensional of any dimension or separable (`ℓ²(ℕ)`). For a cell of
finite-dimensional channels this contains `codesAdaptive`. -/
def codesAdaptiveSep {χ β' β : Type} (N : Cell χ β' β) (n m : ℕ) (s : ℝ) : Prop :=
  codesAdaptive N n m s ∨ HasCode ℕ N n m s

/-- A non-adaptive strategy for `n` calls (p. 5): a transmitter state `ρ_{RB'ⁿ}` and a POVM on
`RBⁿ`; the systems `B'_i` pass through the channels in parallel. -/
structure NAStrategy (R β' β M : Type) (n : ℕ) where
  /-- The transmitter state `ρ_{RB'ⁿ}`. -/
  ρ : Matrix (R × (Fin n → β')) (R × (Fin n → β')) ℂ
  /-- The decoding POVM on `RBⁿ`. -/
  Λ : M → Matrix (R × (Fin n → β)) (R × (Fin n → β)) ℂ

/-- Success probability `(1/|M|) ∑_m Tr[Λ^m (id_R ⊗ N^{x_1(m)} ⊗ ⋯ ⊗ N^{x_n(m)})(ρ)]` of a
non-adaptive protocol. -/
def NAStrategy.succProb {R β' β M χ : Type} [Fintype β'] [Fintype M] {n : ℕ}
    (S : NAStrategy R β' β M n) (N : Cell χ β' β) (enc : M → Fin n → χ) : ℝ :=
  (Fintype.card M : ℝ)⁻¹ *
    ∑ m, (trProd (S.Λ m) (ampl (tensorMap fun i => N (enc m i)) S.ρ)).re

/-- Non-adaptive reading protocols with a finite-dimensional idler `R` of every dimension. -/
def codesNonAdaptive {χ β' β : Type} [Fintype β'] (N : Cell χ β' β) (n m : ℕ) (s : ℝ) : Prop :=
  1 ≤ n ∧ 1 ≤ m ∧ ∃ d : ℕ, ∃ S : NAStrategy (Fin d) β' β (Fin m) n,
    IsState S.ρ ∧ IsPOVM S.Λ ∧ ∃ enc : Fin m → Fin n → χ, s ≤ S.succProb N enc

/-- Achievable rate (Definition 7): for every `ε ∈ (0,1]`, `δ > 0` and all sufficiently large `n`
there is a protocol with `n` calls, rate at least `R − δ` and success probability at least `1 − ε`. -/
def IsAchievable (codes : ℕ → ℕ → ℝ → Prop) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∃ m : ℕ, codes n m (1 - ε) ∧ r - δ ≤ Real.logb 2 m / n

/-- Capacity (Definition 8): the supremum of the achievable rates, in `EReal`. -/
def capacityOf (codes : ℕ → ℕ → ℝ → Prop) : EReal :=
  sSup ((fun r : ℝ => (r : EReal)) '' {r | IsAchievable codes r})

/-- Strong converse rate (Definition 9): for every `ε ∈ [0,1)`, `δ > 0` and all sufficiently large
`n` there is no protocol with `n` calls, rate at least `R + δ` and success probability at least
`1 − ε`. -/
def IsStrongConverseRate (codes : ℕ → ℕ → ℝ → Prop) (r : ℝ) : Prop :=
  ∀ ε : ℝ, 0 ≤ ε → ε < 1 → ∀ δ : ℝ, 0 < δ → ∃ N₀ : ℕ, ∀ n ≥ N₀,
    ∀ m : ℕ, codes n m (1 - ε) → Real.logb 2 m / n < r + δ

/-- Strong converse capacity (Definition 10): the infimum of the strong converse rates, in `EReal`
(`+∞` if there is none). -/
def strongConverseCapacityOf (codes : ℕ → ℕ → ℝ → Prop) : EReal :=
  sInf ((fun r : ℝ => (r : EReal)) '' {r | IsStrongConverseRate codes r})

/-- Zero-error capacity (Definitions 14–15): the supremum of the rates `(1/n) log₂ m` of protocols
with success probability `1` (`ε = 0`), in `EReal`. -/
def zeroErrorCapacityOf (codes : ℕ → ℕ → ℝ → Prop) : EReal :=
  sSup {z : EReal | ∃ n m : ℕ, codes n m 1 ∧ z = ((Real.logb 2 m / n : ℝ) : EReal)}

/-- Strong converse quantum reading capacity `C̃(S_X)` (adaptive strategies, Definition 10) of a
cell on systems of arbitrary dimension, with finite-dimensional or separable reader registers. -/
def strongConverseReadingCapacitySep {χ β' β : Type} (N : Cell χ β' β) : EReal :=
  strongConverseCapacityOf (codesAdaptiveSep N)

/-- Quantum reading capacity `C(S_X)` of a memory cell (adaptive strategies, Definition 8). -/
def readingCapacity {χ β' β : Type} (N : Cell χ β' β) : EReal :=
  capacityOf (codesAdaptive N)

/-- Strong converse quantum reading capacity `C̃(S_X)` (adaptive strategies, Definition 10). -/
def strongConverseReadingCapacity {χ β' β : Type} (N : Cell χ β' β) : EReal :=
  strongConverseCapacityOf (codesAdaptive N)

/-- Non-adaptive quantum reading capacity `C_non-adaptive(S_X)` (Section V-B, p. 9). -/
def nonAdaptiveReadingCapacity {χ β' β : Type} [Fintype β'] (N : Cell χ β' β) : EReal :=
  capacityOf (codesNonAdaptive N)

/-- Zero-error quantum reading capacity `Z(S_X)` (adaptive strategies, Definition 15). -/
def zeroErrorReadingCapacity {χ β' β : Type} (N : Cell χ β' β) : EReal :=
  zeroErrorCapacityOf (codesAdaptive N)

/-- Zero-error non-adaptive quantum reading capacity (Section VII, p. 15). -/
def zeroErrorNonAdaptiveReadingCapacity {χ β' β : Type} [Fintype β'] (N : Cell χ β' β) : EReal :=
  zeroErrorCapacityOf (codesNonAdaptive N)

end QReadingCap


