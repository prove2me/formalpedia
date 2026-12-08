-- Prove2me | Definitions.hex_26.hex_dd.Def_FebitNonlocal_Game
-- name    : FebitNonlocal_Game
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T11:04:29.634099+00:00
-- url     : https://prove2.me/theorems/26dde124-856a-5963-a27c-ec2722a5b768
-- title:
--   Rewiring game: wirings, local Q-QIT strategies and their distributions, coefficients (B.8), (B.17), (B.18), the qubit strategy (B.5)/(B.7), coarse-grained and conditional probabilities
-- statement:
--   **Wirings** (B.1), (Fig. S1): $N$ parties; party $\theta$ prepares a bipartite state on $\theta_R\theta_L$, keeps $\theta_R$ and sends $\theta_L$; a wiring is a permutation $\sigma$ of the parties, party $i$ receiving the half $\theta_L$ of $\theta=\sigma(i)$. For $N=3$ ($A,B,C=0,1,2$, $\alpha,\beta,\gamma=0,1,2$): $ABC$ ($A\leftarrow\gamma$, $B\leftarrow\alpha$, $C\leftarrow\beta$), $ACB$, $AB$, $AC$, $BC$ (the excluded party gets its own half back): the five non-identity permutations. The fixed loop of Theorem B.2 is $1\to2\to\cdots\to N\to1$ (party $i+1$ receives the state of party $i$). The $N$-party wirings of Section I are the $N$-cycles and the $(N-1)$-cycles.
--
--   **Local Q-QIT strategy** (Sections A.1, B, G): for each party $\theta$ Hilbert spaces $H_{\theta R}=\ell^2(\iota_R\theta)$, $H_{\theta L}=\ell^2(\iota_L\theta)$ of arbitrary dimension and a state $\psi_\theta\in H_{\theta R}\hat\otimes H_{\theta L}$; for each party $i$, each possible sender $\theta'$ and input $x\in\{0,1\}$ a four-outcome measurement $\Pi^{(\theta')}_{i,a|x}$ on $H_{\theta'L}\hat\otimes H_{iR}$ (received half first: the paper's $(i_R,i_L)$). It is *valid* if the states are unit vectors and the measurements PVMs. In wiring $\sigma$ the global state is $\bigotimes_\theta\psi_\theta$ (B.3) regrouped by party, and
--   $$P^\sigma(a\mid x)=\Big\|\Big(\bigotimes_i\Pi^{(\sigma i)}_{i,a_i|x_i}\Big)\Psi\Big\|^2 .$$
--
--   **Coefficients** $u^{\pm}_{i,x},v^{\pm}_{i,x}$; constraint (B.8): $|u^\pm|^2+|v^\pm|^2=1$, $u^-=(v^+)^*$, $v^-=-(u^+)^*$. The paper's choice: (B.17) for party $1$: $u^+_{1,0}=-v^-_{1,0}=1/\sqrt{2(2-\sqrt2)}$, $v^+_{1,0}=u^-_{1,0}=(\sqrt2-1)/\sqrt{2(2-\sqrt2)}$, $u^+_{1,1}=-v^-_{1,1}=(\sqrt2-1)/\sqrt{2(2-\sqrt2)}$, $v^+_{1,1}=u^-_{1,1}=1/\sqrt{2(2-\sqrt2)}$; (B.18) for the others: $u^+_{i,0}=-v^-_{i,0}=1$, $v^+_{i,0}=u^-_{i,0}=0$, $u^+_{i,1}=-v^-_{i,1}=v^+_{i,1}=u^-_{i,1}=1/\sqrt2$.
--
--   **Qubit strategy** (B.5), (B.7): $\psi_\theta=(|01\rangle+e^{i\varphi_\theta}|10\rangle)/\sqrt2$ on $\theta_R\theta_L$; party $i$ measures on $(i_R,i_L)$: $\Pi^0=|00\rangle\langle00|$, $\Pi^2=|11\rangle\langle11|$, $\Pi^{1_\pm}_{i,x}=|m^\pm\rangle\langle m^\pm|$, $m^\pm=u^\pm_{i,x}|01\rangle+v^\pm_{i,x}|10\rangle$. With phases summing to $\phi_l$ along a fixed loop and the coefficients (B.17)/(B.18) this is the trusted strategy of Theorem B.2.
--
--   **Distributions on a set $V$ of parties** (the others summed over): coarse-grained probability of token numbers $k$; probability of the event $a_i\in\{1_\pm\}$ for all $i\in V$; probability of $a_i=1_{s_i}$ for all $i\in V$. The token-counting tables (B.9) ($(2,1,0)$ and its permutations $\mapsto1/8$, $(1,1,1)\mapsto1/4$, else $0$) and (B.11) ($(1,1)\mapsto1/2$, $(2,0),(0,2)\mapsto1/4$, else $0$).
--
--   **Formalization Note** The measurements are indexed by the sender of the received half and never by the wiring (locality, Section G p. 38). Strategy data are separated from the validity predicate.
-- source:
--   arXiv:2606.12363v1, Section B, pp. 17-21, Eqs. (B.1)-(B.8), (B.17), (B.18); Section G, p. 38; Section I, p. 47

import Mathlib
import Definitions.hex_7c.hex_a2.Def_FebitNonlocal_Basic

open scoped ENNReal ComplexConjugate

namespace FebitNonlocal

universe u

/-! ## Wirings -/

/-- The fixed loop `1 → 2 → ⋯ → N → 1` of Theorem B.2 (Fig. S2): party `i + 1` receives the half
`L` of the state prepared by party `i`, i.e. party `j` receives from party `j - 1`. -/
def loopPerm (N : ℕ) : Equiv.Perm (Fin N) := (finRotate N).symm

/-- Three-party wirings (B.1) with `A, B, C = 0, 1, 2` and sources `α, β, γ = 0, 1, 2`; a wiring
`σ` sends the half `L` of source `σ i` to party `i`.
`ABC`: A ← γ, B ← α, C ← β. -/
def wABC : Equiv.Perm (Fin 3) := (finRotate 3).symm
/-- `ACB`: A ← β, C ← α, B ← γ. -/
def wACB : Equiv.Perm (Fin 3) := finRotate 3
/-- `AB`: A ← β, B ← α, C keeps γ. -/
def wAB : Equiv.Perm (Fin 3) := Equiv.swap 0 1
/-- `AC`: A ← γ, C ← α, B keeps β. -/
def wAC : Equiv.Perm (Fin 3) := Equiv.swap 0 2
/-- `BC`: B ← γ, C ← β, A keeps α. -/
def wBC : Equiv.Perm (Fin 3) := Equiv.swap 1 2

/-- The five wirings `l ∈ {ABC, ACB, AB, AC, BC}` (B.1); these are the five non-identity
permutations of the three labels. -/
def wirings3 : Finset (Equiv.Perm (Fin 3)) := {wABC, wACB, wAB, wAC, wBC}

/-- The `N`-party wirings of Supplemental Material I: every directed loop through all `N` parties
(an `N`-cycle) and every directed loop through `N - 1` parties, the remaining party receiving back
its own half (an `(N-1)`-cycle with one fixed point). -/
def wiringsN (N : ℕ) : Set (Equiv.Perm (Fin N)) :=
  {σ | σ.cycleType = {N} ∨ σ.cycleType = {N - 1}}

/-! ## Local Q-QIT strategies -/

/-- A local Q-QIT (qubit / boson / distinguishable-particle) strategy for the `N`-party rewiring
game (Sections A.1, B, G, I). Party `θ` prepares a pure state `ψ θ` on `H_{θR} ⊗̂ H_{θL}`
(`H_{θR} = ℓ²(ιR θ)`, `H_{θL} = ℓ²(ιL θ)`, of arbitrary dimension), keeps `θR` and sends `θL`.
After the redistribution party `i` holds the received half `θ'L` (the paper's `i_R`) and its own
`iR`-half (the paper's `i_L`); on input `x` it measures the four-outcome operators
`meas i θ' x a` on `ℓ²(ιL θ' × ιR i) = H_{θ'L} ⊗̂ H_{iR}`. The measurement may depend on the
sender `θ'` of the received half, never on the wiring. -/
structure LocalQStrategy (N : ℕ) where
  /-- index set of an orthonormal basis of the kept half `H_{θR}` -/
  ιR : Fin N → Type u
  /-- index set of an orthonormal basis of the sent half `H_{θL}` -/
  ιL : Fin N → Type u
  /-- the state prepared by party `θ` on `H_{θR} ⊗̂ H_{θL}` -/
  ψ : ∀ θ, L2 (ιR θ × ιL θ)
  /-- the measurement of party `i` holding the half sent by `θ'`, on input `x` -/
  meas : ∀ i θ' : Fin N, Fin 2 → Outcome → (L2 (ιL θ' × ιR i) →L[ℂ] L2 (ιL θ' × ιR i))

namespace LocalQStrategy

variable {N : ℕ}

/-- Unit states and projection-valued measurements. -/
def IsValid (S : LocalQStrategy.{u} N) : Prop :=
  (∀ θ, ‖S.ψ θ‖ = 1) ∧ ∀ i θ' x, IsPVM (S.meas i θ' x)

/-- The independently prepared global state `ψ₀ ⊗ ⋯ ⊗ ψ_{N-1}` (B.3), (A.4), written in the
party-grouped factorization `⊗̂ᵢ (H_{(σ i)L} ⊗̂ H_{iR})` of wiring `σ`: source `σ j` has its half
`L` at party `j` and its half `R` at party `σ j`. -/
noncomputable def globalState (S : LocalQStrategy.{u} N) (σ : Equiv.Perm (Fin N)) :
    (∀ i, S.ιL (σ i) × S.ιR i) → ℂ :=
  fun f => ∏ j, S.ψ (σ j) ((f (σ j)).2, (f j).1)

/-- Born rule: `P^σ(a | x) = ‖(⊗ᵢ Π_{i, aᵢ | xᵢ}^{(σ i)}) Ψ‖²` for the wiring `σ`. -/
noncomputable def prob (S : LocalQStrategy.{u} N) (σ : Equiv.Perm (Fin N)) (a : Fin N → Outcome)
    (x : Fin N → Fin 2) : ℝ :=
  ∑' f, ‖applyParties (Z := fun i => S.ιL (σ i) × S.ιR i)
    (fun i => S.meas i (σ i) (x i) (a i)) (S.globalState σ) f‖ ^ 2

end LocalQStrategy

/-! ## Measurement coefficients -/

/-- Measurement coefficients `u^{s}_{i,x}`, `v^{s}_{i,x}` of (B.6)/(B.7), `s = true` for `+`. -/
structure Coeffs (N : ℕ) where
  u : Fin N → Fin 2 → Bool → ℂ
  v : Fin N → Fin 2 → Bool → ℂ

/-- Constraint (B.8): `|u^±|² + |v^±|² = 1`, `u⁻ = (v⁺)*`, `v⁻ = −(u⁺)*`. -/
def Coeffs.SatisfiesB8 {N : ℕ} (c : Coeffs N) : Prop :=
  ∀ i x, (∀ s, ‖c.u i x s‖ ^ 2 + ‖c.v i x s‖ ^ 2 = 1) ∧
    c.u i x false = conj (c.v i x true) ∧ c.v i x false = -conj (c.u i x true)

/-- The coefficients (B.17) of party `1` (index `0`):
`u⁺_{1,0} = −v⁻_{1,0} = 1/√(2(2−√2))`, `v⁺_{1,0} = u⁻_{1,0} = (√2−1)/√(2(2−√2))`,
`u⁺_{1,1} = −v⁻_{1,1} = (√2−1)/√(2(2−√2))`, `v⁺_{1,1} = u⁻_{1,1} = 1/√(2(2−√2))`;
and (B.18) of every other party: `u⁺_{i,0} = −v⁻_{i,0} = 1`, `v⁺_{i,0} = u⁻_{i,0} = 0`,
`u⁺_{i,1} = −v⁻_{i,1} = v⁺_{i,1} = u⁻_{i,1} = 1/√2`. -/
noncomputable def paperCoeffs (N : ℕ) : Coeffs N :=
  let s : ℂ := ((Real.sqrt (2 * (2 - Real.sqrt 2)))⁻¹ : ℝ)
  let t : ℂ := ((Real.sqrt 2 - 1 : ℝ) : ℂ) * s
  let h : ℂ := ((Real.sqrt 2)⁻¹ : ℝ)
  -- `(u⁺, v⁺)` of party `i` on input `x`
  let up : Fin N → Fin 2 → ℂ := fun i x =>
    if i.val = 0 then (if x = 0 then s else t) else (if x = 0 then 1 else h)
  let vp : Fin N → Fin 2 → ℂ := fun i x =>
    if i.val = 0 then (if x = 0 then t else s) else (if x = 0 then 0 else h)
  { u := fun i x sg => if sg then up i x else vp i x
    v := fun i x sg => if sg then vp i x else -up i x }

/-! ## The qubit strategy of Section B -/

/-- The computational-basis vector `|b⟩` of `ℓ²(β)`. -/
noncomputable def ket {β : Type*} [DecidableEq β] (b : β) : L2 β :=
  toL2 fun c => if c = b then 1 else 0

/-- The rank-one projection `|m⟩⟨m|`. -/
noncomputable def rankOneProj {β : Type*} (m : L2 β) : L2 β →L[ℂ] L2 β :=
  (innerSL ℂ m).smulRight m

/-- The qubit (bosonic) strategy of Section B: party `θ` prepares
`(|01⟩ + e^{iφ_θ}|10⟩)/√2` on `θR θL` (B.5); party `i`, holding `(i_R, i_L)` = (received half,
own half), measures (B.7): `Π⁰ = |00⟩⟨00|`, `Π² = |11⟩⟨11|`,
`Π^{1±}_{i,x} = |m^±⟩⟨m^±|`, `m^± = u^±_{i,x}|01⟩ + v^±_{i,x}|10⟩` (independent of the sender). -/
noncomputable def qubitStrategy {N : ℕ} (φ : Fin N → ℝ) (c : Coeffs N) : LocalQStrategy.{0} N where
  ιR := fun _ => Fin 2
  ιL := fun _ => Fin 2
  ψ := fun θ => toL2 fun p =>
    if p = (0, 1) then ((Real.sqrt 2)⁻¹ : ℂ)
    else if p = (1, 0) then Complex.exp (Complex.I * φ θ) * ((Real.sqrt 2)⁻¹ : ℂ) else 0
  meas := fun i _ x a =>
    match a with
    | .zero => rankOneProj (ket ((0, 0) : Fin 2 × Fin 2))
    | .two => rankOneProj (ket ((1, 1) : Fin 2 × Fin 2))
    | .onePlus => rankOneProj (toL2 fun p =>
        if p = (0, 1) then c.u i x true else if p = (1, 0) then c.v i x true else 0)
    | .oneMinus => rankOneProj (toL2 fun p =>
        if p = (0, 1) then c.u i x false else if p = (1, 0) then c.v i x false else 0)

/-! ## Coarse-grained and conditional distributions -/

/-- Coarse-grained probability (`1±` merged into `1`) that the parties in `V` report the token
numbers `k`, the other parties' outcomes summed over. -/
noncomputable def coarseOn {N : ℕ} (P : (Fin N → Outcome) → (Fin N → Fin 2) → ℝ)
    (V : Finset (Fin N)) (k : Fin N → ℕ) (x : Fin N → Fin 2) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin N → Outcome => ∀ i ∈ V, (a i).tokens = k i), P a x

/-- Probability of the event `aᵢ ∈ {1₊, 1₋}` for every `i ∈ V`. -/
noncomputable def oneEventOn {N : ℕ} (P : (Fin N → Outcome) → (Fin N → Fin 2) → ℝ)
    (V : Finset (Fin N)) (x : Fin N → Fin 2) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin N → Outcome => ∀ i ∈ V, (a i).tokens = 1), P a x

/-- Probability that every party `i ∈ V` reports `1_{sᵢ}` (`s i = true` for `1₊`), the other
parties' outcomes summed over. -/
noncomputable def oneOutcomeOn {N : ℕ} (P : (Fin N → Outcome) → (Fin N → Fin 2) → ℝ)
    (V : Finset (Fin N)) (s : Fin N → Bool) (x : Fin N → Fin 2) : ℝ :=
  ∑ a ∈ Finset.univ.filter (fun a : Fin N → Outcome => ∀ i ∈ V, a i = Outcome.one (s i)), P a x

/-- The token-counting distribution (B.9) of a three-party loop:
`(2,1,0), (2,0,1), (1,2,0), (0,2,1), (0,1,2), (1,0,2) ↦ 1/8`, `(1,1,1) ↦ 1/4`, else `0`. -/
noncomputable def threeLoopTokens (k : Fin 3 → ℕ) : ℝ :=
  if k = ![2, 1, 0] ∨ k = ![2, 0, 1] ∨ k = ![1, 2, 0] ∨ k = ![0, 2, 1] ∨ k = ![0, 1, 2] ∨
      k = ![1, 0, 2] then 1 / 8
  else if k = ![1, 1, 1] then 1 / 4 else 0

/-- The token-counting distribution (B.11) of a two-party loop on `V = {i, j}`:
`(1,1) ↦ 1/2`, `(2,0), (0,2) ↦ 1/4`, else `0`. -/
noncomputable def twoLoopTokens (ki kj : ℕ) : ℝ :=
  if ki = 1 ∧ kj = 1 then 1 / 2 else if (ki = 2 ∧ kj = 0) ∨ (ki = 0 ∧ kj = 2) then 1 / 4 else 0

end FebitNonlocal


