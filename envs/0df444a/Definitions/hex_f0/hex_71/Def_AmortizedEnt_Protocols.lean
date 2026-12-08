-- Prove2me | Definitions.hex_f0.hex_71.Def_AmortizedEnt_Protocols
-- name    : AmortizedEnt_Protocols
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:10:59.612511+00:00
-- url     : https://prove2.me/theorems/f07100cb-58bb-5bc2-9cab-1cb1efd0a004
-- title:
--   Secret-key-agreement and PPT-assisted protocols, private states, capacities $P^\leftrightarrow$ and $Q_{PPT,\leftrightarrow}$
-- statement:
--   An **$n$-use protocol** over $\mathcal N_{A\to B}$ assisted by a class of bipartite channels (LOCC or PPT) starts with a channel $\mathcal L^{(1)}_{\emptyset\to A_1'A_1B_1'}$, alternates channel uses $\sigma^{(i)}=\mathcal N_{A_i\to B_i}(\rho^{(i)})$ with assisting channels $\mathcal L^{(i+1)}_{A_i'B_iB_i'\to A_{i+1}'A_{i+1}B_{i+1}'}$, and ends with $\mathcal L^{(n+1)}$ producing Alice's and Bob's outputs (Section 3.1, Figure 2). The local systems $A_i',B_i'$ are finite-dimensional but arbitrarily large.
--
--   A **private state** is $\gamma=U(\Phi_{K_AK_B}\otimes\theta_{S_AS_B})U^\dagger$ with $\theta$ a shield state, $\Phi_{K_AK_B}=\frac1K\sum_{i,j}|i\rangle\langle j|\otimes|i\rangle\langle j|$ and twisting unitary $U=\sum_{i,j}|i\rangle\langle i|\otimes|j\rangle\langle j|\otimes U^{ij}$ (3.14)–(3.15). An LOCC-assisted protocol with $n\ge1$ is an **$(n,K,\varepsilon)$ secret-key-agreement protocol** ($\varepsilon\in[0,1]$) if its final state on $K_AS_A:K_BS_B$ satisfies $F(\omega,\gamma)\ge1-\varepsilon$ for some private state $\gamma$ (3.13), $F(\tau,\kappa)=\|\sqrt\tau\sqrt\kappa\|_1^2$. A PPT-assisted protocol is an **$(n,M,\varepsilon)$ PPT-assisted quantum communication protocol** if $F(\omega_{M_AM_B},\Phi_{M_AM_B})\ge1-\varepsilon$ (4.3). A rate $R$ is **achievable** if for all $\varepsilon\in(0,1)$, $\delta>0$ and all sufficiently large $n$ there is an $(n,K,\varepsilon)$ protocol with $K\ge2^{n(R-\delta)}$; $P^\leftrightarrow(\mathcal N)$ and $Q_{PPT,\leftrightarrow}(\mathcal N)$ are the suprema of the achievable rates.
--
--   **Formalization Note** (i) The criterion is the bipartite form (3.13), which the paper states is fully equivalent to (3.11); the shields $S_A,S_B$ are arbitrary local outputs of the final channel, so every purified protocol of Section 3.2 is included. (ii) The paper's "$(n,2^{n(R-\delta)},\varepsilon)$ protocol" is read as $K\ge2^{n(R-\delta)}$ ($K$ is a natural number). (iii) Capacities are suprema in the extended reals. (iv) The assisting-class condition is imposed on the initial channel, the $n-1$ intermediate channels and the final channel.
-- source:
--   E. Kaur, M. M. Wilde, Amortized entanglement of a quantum channel and approximately teleportation-simulable channels, arXiv:1707.07721v3, pp. 13–16 (Sections 3.1–3.3, Eqs. (3.1)–(3.4), (3.11)–(3.15)), p. 19 (Section 4.2, Eq. (4.3))

import Mathlib
import Definitions.hex_79.hex_71.Def_AmortizedEnt_Basic
import Definitions.hex_37.hex_b4.Def_AmortizedEnt_Simulation
import Definitions.hex_ce.hex_a5.Def_WildeQIT_EntManip_IsLOCC
import Definitions.hex_30.hex_67.Def_WildeQIT_fidelity

open Matrix
open scoped Kronecker

noncomputable section

namespace AmortizedEnt

/-!
# Secret-key-agreement and PPT-assisted quantum communication protocols; capacities

Kaur–Wilde, arXiv:1707.07721v3, Sections 3.1–3.3 (pp. 13–16) and 4.2 (p. 19).
-/

/-- A class of bipartite channels `C:D → C':D'` (first factor: sender Alice, second: receiver
Bob), e.g. LOCC channels or PPT channels. -/
def ChannelClass : Type 1 :=
  ∀ (c d c' d' : Type) [Fintype c] [DecidableEq c] [Fintype d] [DecidableEq d]
    [Fintype c'] [DecidableEq c'] [Fintype d'] [DecidableEq d'],
    (Matrix (c × d) (c × d) ℂ → Matrix (c' × d') (c' × d') ℂ) → Prop

/-- LOCC channels (published `WildeQIT.EntManip.IsLOCC`). -/
def loccClass : ChannelClass :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ L => WildeQIT.EntManip.IsLOCC L

/-- PPT channels (`IsPPTChannel`, Section 4.1). -/
def pptClass : ChannelClass :=
  fun _ _ _ _ _ _ _ _ _ _ _ _ P => IsPPTChannel P

/-- **An `n`-use protocol over `N_{A→B}` assisted by channels of class `C`** (Section 3.1,
Eqs. (3.1)–(3.4), Figure 2; Section 4.2 with PPT channels). Alice's and Bob's local systems
`A'_i = Fin (α i)`, `B'_i = Fin (β i)` are finite but arbitrarily large.
* `init` = `L^{(1)}_{∅→A'_1A_1B'_1}` (input: the trivial system on both sides), giving
  `ρ^{(1)} = init(1)` on the cut `A'_1A_1 : B'_1`;
* channel use `i` (0-based): `σ^{(i)} = N_{A_i→B_i}(ρ^{(i)})` on the cut `A'_i : B_iB'_i`;
* `step i` = `L^{(i+1)}_{A'_iB_iB'_i → A'_{i+1}A_{i+1}B'_{i+1}}`, giving `ρ^{(i+1)}`;
* `final` = `L^{(n+1)}_{A'_nB_nB'_n → O_A O_B}` acting on the state after the last use.
The class condition is required of `init`, of the `n − 1` intermediate steps and of `final`. -/
structure AssistedProtocol (C : ChannelClass) {A B : Type} [Fintype A] [DecidableEq A]
    [Fintype B] [DecidableEq B] (N : WildeQIT.QChannel A B) (n : ℕ)
    (oA oB : Type) [Fintype oA] [DecidableEq oA] [Fintype oB] [DecidableEq oB] where
  /-- Dimension of Alice's local system `A'_i`. -/
  α : ℕ → ℕ
  /-- Dimension of Bob's local system `B'_i`. -/
  β : ℕ → ℕ
  /-- The initial channel `L^{(1)}_{∅→A'_1A_1B'_1}`. -/
  init : Matrix (Unit × Unit) (Unit × Unit) ℂ →
    Matrix ((Fin (α 0) × A) × Fin (β 0)) ((Fin (α 0) × A) × Fin (β 0)) ℂ
  /-- The channel applied after channel use `i`. -/
  step : (i : ℕ) → Matrix (Fin (α i) × (B × Fin (β i))) (Fin (α i) × (B × Fin (β i))) ℂ →
    Matrix ((Fin (α (i + 1)) × A) × Fin (β (i + 1))) ((Fin (α (i + 1)) × A) × Fin (β (i + 1))) ℂ
  /-- The final channel producing Alice's and Bob's output systems. -/
  final : Matrix (Fin (α (n - 1)) × (B × Fin (β (n - 1))))
      (Fin (α (n - 1)) × (B × Fin (β (n - 1)))) ℂ → Matrix (oA × oB) (oA × oB) ℂ
  init_mem : C _ _ _ _ init
  step_mem : ∀ i, i + 1 < n → C _ _ _ _ (step i)
  final_mem : C _ _ _ _ final

namespace AssistedProtocol

variable {C : ChannelClass} {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
  {N : WildeQIT.QChannel A B} {n : ℕ} {oA oB : Type} [Fintype oA] [DecidableEq oA]
  [Fintype oB] [DecidableEq oB]

/-- The state `ρ^{(i+1)}_{A'_{i+1}A_{i+1}B'_{i+1}}` before channel use `i` (0-based). -/
def before (P : AssistedProtocol C N n oA oB) :
    (i : ℕ) → Matrix ((Fin (P.α i) × A) × Fin (P.β i)) ((Fin (P.α i) × A) × Fin (P.β i)) ℂ
  | 0 => P.init 1
  | i + 1 => P.step i (amortOut N (before P i))

/-- The final state `ω_{O_AO_B} = L^{(n+1)}(σ^{(n)})` of the protocol (Eq. (3.4)). -/
def finalState (P : AssistedProtocol C N n oA oB) : Matrix (oA × oB) (oA × oB) ℂ :=
  P.final (amortOut N (P.before (n - 1)))

end AssistedProtocol

/-- **Private state** (Eq. (3.14), p. 15, [HHHO05b, HHHO09]) on `K_AS_A : K_BS_B` (index
`(K × S_A) × (K × S_B)`): `γ = U(Φ_{K_AK_B} ⊗ θ_{S_AS_B})U†` with `θ` a state of the shields,
`Φ_{K_AK_B} = (1/K) ∑_{i,j} |i⟩⟨j| ⊗ |i⟩⟨j|` and twisting unitary
`U = ∑_{i,j} |i⟩⟨i|_{K_A} ⊗ |j⟩⟨j|_{K_B} ⊗ U^{ij}_{S_AS_B}`. Multiplying out,
`γ = (1/K) ∑_{i,j} |ii⟩⟨jj| ⊗ U^{ii} θ U^{jj†}`. -/
def IsPrivateState {K sA sB : Type} [Fintype K] [DecidableEq K] [Fintype sA] [DecidableEq sA]
    [Fintype sB] [DecidableEq sB] (γ : Matrix ((K × sA) × (K × sB)) ((K × sA) × (K × sB)) ℂ) :
    Prop :=
  ∃ (θ : Matrix (sA × sB) (sA × sB) ℂ) (U : K → K → Matrix (sA × sB) (sA × sB) ℂ),
    WildeQIT.IsDensityOperator θ ∧ (∀ i j, U i j ∈ Matrix.unitaryGroup (sA × sB) ℂ) ∧
    γ = Matrix.of fun p q =>
      if p.1.1 = p.2.1 ∧ q.1.1 = q.2.1 then
        ((Fintype.card K : ℂ))⁻¹ *
          (U p.1.1 p.2.1 * θ * (U q.1.1 q.2.1)ᴴ) (p.1.2, p.2.2) (q.1.2, q.2.2)
      else 0

/-- **`(n, K, ε)` secret-key-agreement protocol** over `N` (Sections 3.1–3.3): `n ≥ 1` channel
uses interleaved with LOCC channels, final LOCC channel producing the key systems `K_A, K_B`
(dimension `K`) and shield systems `S_A, S_B` (arbitrary finite dimensions), with
`F(ω_{K_AS_AK_BS_B}, γ_{K_AS_AK_BS_B}) ≥ 1 − ε` for some private state `γ` (criterion (3.13)),
`F(τ, κ) = ‖√τ√κ‖₁²` the (squared) fidelity (published `WildeQIT.fidelity`), and `ε ∈ [0, 1]`. -/
def IsSKACode {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : WildeQIT.QChannel A B) (n K : ℕ) (ε : ℝ) : Prop :=
  1 ≤ n ∧ 0 ≤ ε ∧ ε ≤ 1 ∧
  ∃ (sA sB : ℕ) (P : AssistedProtocol loccClass N n (Fin K × Fin sA) (Fin K × Fin sB))
    (γ : Matrix ((Fin K × Fin sA) × (Fin K × Fin sB)) ((Fin K × Fin sA) × (Fin K × Fin sB)) ℂ),
    IsPrivateState γ ∧ 1 - ε ≤ WildeQIT.fidelity P.finalState γ

/-- **`(n, M, ε)` PPT-assisted quantum communication protocol** (Section 4.2, p. 19): the same
structure with every LOCC channel (initial one included) replaced by a PPT channel, final state
`ω_{M_AM_B}` with `F(ω_{M_AM_B}, Φ_{M_AM_B}) ≥ 1 − ε`, `Φ` maximally entangled of Schmidt rank
`M` (Eq. (3.15)), `n ≥ 1`, `ε ∈ [0, 1]`. -/
def IsPPTCode {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : WildeQIT.QChannel A B) (n M : ℕ) (ε : ℝ) : Prop :=
  1 ≤ n ∧ 0 ≤ ε ∧ ε ≤ 1 ∧
  ∃ P : AssistedProtocol pptClass N n (Fin M) (Fin M),
    1 - ε ≤ WildeQIT.fidelity P.finalState (maxEntangled (Fin M))

/-- Achievable rate for secret key agreement (p. 16): for all `ε ∈ (0, 1)`, `δ > 0` and all
sufficiently large `n` there is an `(n, K, ε)` protocol with `K ≥ 2^{n(R−δ)}` (the paper's
"`(n, 2^{n(R−δ)}, ε)` protocol", `K` a natural number). -/
def IsAchievableSKARate {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : WildeQIT.QChannel A B) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ K : ℕ, (2 : ℝ) ^ ((n : ℝ) * (R - δ)) ≤ K ∧ IsSKACode N n K ε

/-- Secret-key-agreement capacity `P^↔(N)` (p. 16): the supremum of all achievable rates, in
`EReal`. -/
def skaCapacity {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : WildeQIT.QChannel A B) : EReal :=
  sSup {x : EReal | ∃ R : ℝ, IsAchievableSKARate N R ∧ x = (R : EReal)}

/-- Achievable rate for PPT-assisted quantum communication (p. 19), as for secret key agreement
with `(n, M, ε)` PPT-assisted protocols, `M ≥ 2^{n(R−δ)}`. -/
def IsAchievablePPTRate {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : WildeQIT.QChannel A B) (R : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ε < 1 → ∀ δ : ℝ, 0 < δ → ∃ n₀ : ℕ, ∀ n ≥ n₀,
    ∃ M : ℕ, (2 : ℝ) ^ ((n : ℝ) * (R - δ)) ≤ M ∧ IsPPTCode N n M ε

/-- PPT-assisted quantum capacity `Q_{PPT,↔}(N)` (p. 19): the supremum of all achievable rates,
in `EReal`. -/
def pptCapacity {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (N : WildeQIT.QChannel A B) : EReal :=
  sSup {x : EReal | ∃ R : ℝ, IsAchievablePPTRate N R ∧ x = (R : EReal)}

end AmortizedEnt


