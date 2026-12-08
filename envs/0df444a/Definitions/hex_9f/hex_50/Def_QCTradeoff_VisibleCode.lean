-- Prove2me | Definitions.hex_9f.hex_50.Def_QCTradeoff_VisibleCode
-- name    : QCTradeoff_VisibleCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:21:50.213518+00:00
-- url     : https://prove2.me/theorems/9f50346b-45ce-54a4-bf15-68b680478f35
-- title:
--   Visible codes, $Q^*(R)$, $M_\epsilon$, $\bar M_\epsilon$, $M(E,R)$, $X_\epsilon$, typical sequences and $\eta$
-- statement:
--   A **visible code** of block length $n$ for labels $\iota$ and output $(\mathbb C^H)^{\otimes n}$ (Definition 2.1 with a visible encoder) consists of a quantum register of any dimension $d_B$, a classical register of any dimension $d_C$, a valid classical-quantum encoding $I\mapsto E(I)=\sum_jp(j|I)\omega_{I,j}\otimes|j\rangle\langle j|$ of every label sequence $I\in\iota^n$ (Eq. (9)), and a CPTP decoder $D:B\otimes C\to(\mathbb C^H)^{\otimes n}$. For a weight $q$ on $\iota^n$ its average fidelity is $\sum_Iq(I)\langle\phi_I|D(E(I))|\phi_I\rangle$ (Eq. (8)); its rates are $\mathrm{csupp}=\frac1n\log d_C$ and $\mathrm{qsupp}=\frac1n\log d_B$ (Definition 2.3).
--
--   $E$ **can be visibly compressed to $R$ bits plus $Q$ qubits per signal** (Definition 2.4) if for all $\epsilon,\delta>0$ there is $N$ such that for every $n>N$ some visible code has fidelity $\ge1-\epsilon$ under $p_I$, $\mathrm{csupp}\le R+\delta$ and $\mathrm{qsupp}\le Q+\delta$. $Q^*(R)$ is the infimum of such $Q$ (Definition 2.5).
--
--   $M_\epsilon(E,R)$ (Eq. (24)), for any ensemble $E$ (in particular a block ensemble $E^{\otimes n}$), is the infimum of $S(A:B|C)$ over all valid visible encodings into registers of any finite dimensions with $S(A:C)\le R$ that admit a CPTP decoder with $\sum_lp_lF(\phi_l,(D\circ E)(l))\ge1-\epsilon$ (the set $T_\epsilon(E,R)$). $\bar M_\epsilon(E^{\otimes n},R)$ is the same for the block ensemble with the **mean letterwise fidelity** $\sum_Ip_I\bar F_I\ge1-\epsilon$, $\bar F_I=\frac1n\sum_kF(\phi_{i_k},\mathrm{Tr}_{\neq k}(D\circ E)(I))$ (Eqs. (55)-(56)); the single-letter $\bar M_\epsilon(E,R)$ is the case $n=1$.
--
--   $M(E,R)$ (Eqs. (41)-(43)) is the infimum of $S(A:B|C)$ over all classical channels $p(\cdot|\cdot):\iota\to J$ into a finite alphabet $J$ of any size with $S(A:C)\le R$, for the perfect encoding $E(i)=|\phi_i\rangle\langle\phi_i|\otimes\sum_jp(j|i)|j\rangle\langle j|$. $X_\epsilon(E,R)=R+M_\epsilon(E,R)$ for the single copy (p. 31).
--
--   $N(i|I)$ counts the occurrences of $i$ in $I$; the **typical sequences** are $T_{p,\delta}=\{I:\forall i,\ |N(i|I)/n-p(i)|\le\delta/\sqrt n\}$ (Eq. (64)); $\eta(x)=-x\log x$ for $x\le1/4$ and $1/2$ for $x>1/4$ (Eq. (53)).
--
--   **Formalization Note** Registers are `Fin d_B`, `Fin d_C` for arbitrary $d_B,d_C\in\mathbb N$, so rates are $\frac1n\log_2\dim$ and not integer qubit counts. Decoders are the published Kraus-form channels. The alphabet $J$ in $M$ is `Fin k` for every $k$, so the infimum ranges over a set of reals in one universe. All infima are real `sInf`. The sets are bounded below by 0 ($S(A:B|C)\ge0$, $\mathrm{qsupp}\ge0$) and nonempty for $R\ge0$, $\epsilon\ge0$ (keep the state in $B$ with a trivial $C$; for $Q^*$ take $Q=\log d$). For $R<0$ the sets are empty and `sInf ∅ = 0`; every theorem assumes $R\ge0$ where that matters. $\eta$ and $T_{p,\delta}$ are only used with $n\ge1$.
-- source:
--   P. Hayden, R. Jozsa, A. Winter, Trading quantum for classical resources in quantum data compression, arXiv:quant-ph/0204038v1, Definitions 2.1, 2.3-2.5, pp. 6-8; Eq. (24), p. 10; Eqs. (41)-(43), p. 13; Eq. (53), p. 15; Eqs. (55)-(56), p. 16; Eq. (64), p. 18; Section 7, p. 31

import Mathlib
import Definitions.hex_01.hex_96.Def_QCTradeoff_Ensemble
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

/-!
Visible quantum-classical codes, the trade-off function `Q*(R)`, the functions `M_ε`, `M̄_ε`,
`M(E, R)` and `X_ε`, typical sequences and the function `η` (Hayden, Jozsa, Winter, *Trading quantum
for classical resources in quantum data compression*, arXiv:quant-ph/0204038v1: Definitions 2.1,
2.3-2.5, pp. 6-8; Eq. (24), p. 10; Eqs. (41)-(43), p. 13; Eqs. (53), p. 15; Eqs. (55)-(56),
p. 16; Section 7, p. 31; Eq. (64), p. 18).

Decoders are quantum channels in Kraus form (the published `WildeQIT.QChannel`). Registers have
arbitrary finite dimensions `d_B`, `d_C` (`Fin d_B`, `Fin d_C`); rates are `(1/n) log₂ dim`.
-/

namespace QCTradeoff

/-- A **visible code** for blocks of length `n` of labels `ι` with output space `(ℂ^H)^{⊗n}`
(Definition 2.1 with a visible encoder, Eq. (9)): registers of dimensions `d_B` (quantum) and `d_C`
(classical), a valid classical-quantum encoding `I ↦ ∑_j p(j|I) ω_{I,j} ⊗ |j⟩⟨j|` of every label
sequence `I`, and a CPTP decoder from `B ⊗ C` to `(ℂ^H)^{⊗n}`. -/
structure VisibleCode (ι H : Type) [Fintype H] [DecidableEq H] (n : ℕ) where
  /-- Dimension of the quantum register `B`. -/
  dB : ℕ
  /-- Dimension of the classical register `C`. -/
  dC : ℕ
  /-- The encoder, any association of label sequences to classical-quantum states. -/
  enc : CQEncoder (Fin n → ι) (Fin dB) (Fin dC)
  /-- The decoder, a CPTP map `B ⊗ C → (ℂ^H)^{⊗n}`. -/
  dec : WildeQIT.QChannel (Fin dB × Fin dC) (Fin n → H)
  /-- The encoder outputs are classical-quantum states. -/
  enc_valid : enc.IsValid

/-- The output `(D ∘ E)(I)` of the code on the label sequence `I`. -/
noncomputable def VisibleCode.output {ι H : Type} [Fintype H] [DecidableEq H] {n : ℕ}
    (c : VisibleCode ι H n) (I : Fin n → ι) : Matrix (Fin n → H) (Fin n → H) ℂ :=
  c.dec.apply (c.enc.state I)

/-- The average fidelity `∑_I q(I) ⟨ϕ_I| D(E(I)) |ϕ_I⟩` of the code for the states `ψ` under a
weight `q` on label sequences (Eq. (8); Eq. (102) with `q = p_1 ⊗ ⋯ ⊗ p_n`). -/
noncomputable def VisibleCode.avgFid {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] {n : ℕ}
    (c : VisibleCode ι H n) (ψ : ι → H → ℂ) (q : (Fin n → ι) → ℝ) : ℝ :=
  ∑ I, q I * fid (blockVec ψ I) (c.output I)

/-- The classical rate `csupp = (1/n) log₂ dim H_C` (Definition 2.3). -/
noncomputable def VisibleCode.csupp {ι H : Type} [Fintype H] [DecidableEq H] {n : ℕ}
    (c : VisibleCode ι H n) : ℝ :=
  Real.logb 2 c.dC / n

/-- The quantum rate `qsupp = (1/n) log₂ dim H_B` (Definition 2.3). -/
noncomputable def VisibleCode.qsupp {ι H : Type} [Fintype H] [DecidableEq H] {n : ℕ}
    (c : VisibleCode ι H n) : ℝ :=
  Real.logb 2 c.dB / n

/-- **Definition 2.4 (visible).** The source `E` can be visibly compressed to `R` classical bits plus
`Q` qubits per signal: for all `ε, δ > 0` there is `N` such that for every `n > N` some visible code
of block length `n` has fidelity at least `1 − ε` and rates `csupp ≤ R + δ`, `qsupp ≤ Q + δ`. -/
def CanCompress {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (R Q : ℝ) : Prop :=
  ∀ ε > (0 : ℝ), ∀ δ > (0 : ℝ), ∃ N : ℕ, ∀ n > N, ∃ c : VisibleCode ι H n,
    1 - ε ≤ c.avgFid E.ψ (blockProb E.p) ∧ c.csupp ≤ R + δ ∧ c.qsupp ≤ Q + δ

/-- **Definition 2.5.** `Q*(R)`, the infimum of the qubit rates `Q` for which `E` can be visibly
compressed to `R` bits plus `Q` qubits per signal. -/
noncomputable def Qstar {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (R : ℝ) : ℝ :=
  sInf {Q : ℝ | CanCompress E R Q}

/-- **`M_ε(E, R)`** (p. 10, Eq. (24)) for an ensemble `E` with labels `L` on `ℂ^K` (for instance the
block ensemble `E^{⊗n}`): the infimum of `S(A : B|C)` over all valid visible encodings into
registers of any finite dimensions with `S(A : C) ≤ R` that admit a CPTP decoder of average
fidelity `∑_l p_l F(ϕ_l, (D ∘ E)(l)) ≥ 1 − ε` (the set `T_ε(E, R)`). -/
noncomputable def Meps {L K : Type} [Fintype L] [Fintype K] [DecidableEq K] (E : Ensemble L K)
    (ε R : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ (dB dC : ℕ) (e : CQEncoder L (Fin dB) (Fin dC)), e.IsValid ∧
    infoAC E.p e.ch ≤ R ∧
    (∃ D : WildeQIT.QChannel (Fin dB × Fin dC) K,
      1 - ε ≤ ∑ l, E.p l * fid (E.ψ l) (D.apply (e.state l))) ∧
    x = condMI E.p e.ch e.ω}

/-- Embedding of the letter `a` at position `k` into the configuration `z` of the other positions. -/
def insertAt {H : Type} {n : ℕ} (k : Fin n) (a : H) (z : {i : Fin n // i ≠ k} → H) : Fin n → H :=
  fun i => if h : i = k then a else z ⟨i, h⟩

/-- The reduced state `Tr_{≠k} ρ` of the `k`-th factor of a state on `(ℂ^H)^{⊗n}`. -/
noncomputable def margAt {H : Type} [Fintype H] {n : ℕ} (k : Fin n)
    (ρ : Matrix (Fin n → H) (Fin n → H) ℂ) : Matrix H H ℂ :=
  fun a b => ∑ z : {i : Fin n // i ≠ k} → H, ρ (insertAt k a z) (insertAt k b z)

/-- The mean letterwise fidelity term `F̄_I = (1/n) ∑_k F(ϕ_{i_k}, Tr_{≠k} σ)` of an output `σ` for the
label sequence `I` (Eq. (56)). -/
noncomputable def letterFid {ι H : Type} [Fintype H] {n : ℕ} (ψ : ι → H → ℂ) (I : Fin n → ι)
    (σ : Matrix (Fin n → H) (Fin n → H) ℂ) : ℝ :=
  (1 / (n : ℝ)) * ∑ k, fid (ψ (I k)) (margAt k σ)

/-- **`M̄_ε(E^{⊗n}, R)`** (Section 3.4, pp. 15-16): defined as `M_ε(E^{⊗n}, R)` but with the mean
letterwise fidelity `∑_I p_I F̄_I ≥ 1 − ε` (Eqs. (55)-(56)) in place of the block fidelity. -/
noncomputable def MbarEps {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (n : ℕ) (ε R : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ (dB dC : ℕ) (e : CQEncoder (Fin n → ι) (Fin dB) (Fin dC)), e.IsValid ∧
    infoAC (blockProb E.p) e.ch ≤ R ∧
    (∃ D : WildeQIT.QChannel (Fin dB × Fin dC) (Fin n → H),
      1 - ε ≤ ∑ I, blockProb E.p I * letterFid E.ψ I (D.apply (e.state I))) ∧
    x = condMI (blockProb E.p) e.ch e.ω}

/-- `S(A : C)` for a perfect encoding `E(i) = |ϕ_i⟩⟨ϕ_i| ⊗ ∑_j p(j|i) |j⟩⟨j|` (Eq. (41)): the
classical mutual information `H(i : j)`. -/
noncomputable def perfAC {ι H : Type} [Fintype ι] {k : ℕ} (E : Ensemble ι H)
    (ch : ι → Fin k → ℝ) : ℝ :=
  infoAC E.p ch

/-- `S(A : B|C)` for the perfect encoding of Eq. (41): `condMI` with `ω_{i,j} = |ϕ_i⟩⟨ϕ_i|`, which equals
`∑_j q_j S(∑_i q(i|j) |ϕ_i⟩⟨ϕ_i|)` (Eq. (163)) for unit vectors. -/
noncomputable def perfABgC {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] {k : ℕ}
    (E : Ensemble ι H) (ch : ι → Fin k → ℝ) : ℝ :=
  condMI E.p ch (fun i _ => proj (E.ψ i))

/-- **`M(E, R)`** (Eqs. (42)-(43)): the infimum of `S(A : B|C)` over all classical channels
`p(·|·) : ι → J` into a finite alphabet `J` of any size (`J = Fin k`, every `k`) with
`S(A : C) ≤ R`, for the state `∑_i p_i |i⟩⟨i| ⊗ |ϕ_i⟩⟨ϕ_i| ⊗ ∑_j p(j|i) |j⟩⟨j|`. -/
noncomputable def Mfun {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (R : ℝ) : ℝ :=
  sInf {x : ℝ | ∃ (k : ℕ) (ch : ι → Fin k → ℝ), IsStochastic ch ∧ perfAC E ch ≤ R ∧
    x = perfABgC E ch}

/-- `X_ε(E, R) = R + M_ε(E, R)` (Section 7, p. 31), for the single-copy ensemble, where block and
mean letterwise fidelity coincide. -/
noncomputable def Xeps {ι H : Type} [Fintype ι] [Fintype H] [DecidableEq H] (E : Ensemble ι H)
    (ε R : ℝ) : ℝ :=
  R + Meps E ε R

/-- The number `N(i|I)` of occurrences of the letter `i` in the sequence `I`. -/
def occ {ι : Type} [DecidableEq ι] {n : ℕ} (I : Fin n → ι) (i : ι) : ℕ :=
  (Finset.univ.filter fun k => I k = i).card

/-- The typical sequences `T_{p,δ} = {I ∈ ιⁿ : ∀ i, |N(i|I)/n − p(i)| ≤ δ/√n}` (Eq. (64)). -/
def typicalSet {ι : Type} [DecidableEq ι] (p : ι → ℝ) (n : ℕ) (δ : ℝ) : Set (Fin n → ι) :=
  {I | ∀ i, |(occ I i : ℝ) / n - p i| ≤ δ / Real.sqrt n}

/-- `η(x) = −x log₂ x` for `x ≤ 1/4` and `1/2` for `x > 1/4` (Eq. (53)). -/
noncomputable def eta (x : ℝ) : ℝ :=
  if x ≤ 1 / 4 then -x * Real.logb 2 x else 1 / 2

end QCTradeoff


