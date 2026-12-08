-- Prove2me | Definitions.hex_23.hex_a8.Def_UnifiedStrongConverse_Codes
-- name    : UnifiedStrongConverse_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:29:31.542341+00:00
-- url     : https://prove2.me/theorems/23a877fc-7592-5014-8123-e3f8a96a04ef
-- title:
--   Classical and quantum codes over a quantum channel, unentangled inputs (52), $E_0$ (49), (83), $g$ (84), $C^{(1)}$ and $Q$ sets, the erasure channel, $h$ (111) and $g$ (A28)
-- statement:
--   A channel $N:A'\to B$ is a CPTP linear map; $n$ uses are its tensor power $N^{\otimes n}$ on $A'^n\to B^n$. Codes are defined for one use of any channel; an $n$-use code is a code for $N^{\otimes n}$. $M$ is the number of messages and $R=\log M/n$.
--
--   * **Classical code** (p. 6): randomized encoder $P_{X|S}$ (stochastic, $S$ uniform on $M$ messages), signal states $\rho_x$, a POVM $\{\Lambda_y\}$, randomized decoder $P_{\hat S|Y}$. Input distribution $P_X(x)=\frac1M\sum_sP_{X|S}(x|s)$; output cq state $\rho^{MB}=\sum_xP_X(x)|x\rangle\langle x|\otimes N(\rho_x)$ (28)-(29); error $\Pr\{S\neq\hat S\}=1-\frac1M\sum_{s,x,y}P_{X|S}(x|s)\mathrm{Tr}(\Lambda_yN(\rho_x))P_{\hat S|Y}(s|y)$ (30).
--   * **Unentangled inputs** (52): the code's alphabet is $X_1^n$, $P_X(x^n)=\prod_iP(x_i)$ and $\rho_{x^n}=\otimes_i\rho_{x_i}$ whenever $P_X(x^n)>0$.
--   * **Quantum code** (pp. 10-11): $|A|=|S|=M$, $\phi^{AS}$ maximally entangled, CPTP encoder $E^{S\to A'}$, CPTP decoder $T^{B\to\hat S}$; channel input $(\mathrm{id}_A\otimes E)(\phi)$ (67), output $(\mathrm{id}_A\otimes N\circ E)(\phi)$ (68), fidelity $\langle\phi|(\mathrm{id}_A\otimes T\circ N\circ E)(\phi)|\phi\rangle$ (70).
--   * $E_0(s,N)\{P_X,\rho_x\}=-\log\mathrm{Tr}(\sum_xP_X(x)N(\rho_x)^{1/(s+1)})^{s+1}$ (49); $g(s)=-\log\mathrm{Tr}[\mathrm{Tr}_A(\sigma^{AB})^{1/(1+s)}]^{s+1}$ (84); $E_0(s,N)_\rho=g$ at $\sigma=(\mathrm{id}\otimes N)(\rho^{AA'})$ (83).
--   * The set of Holevo quantities $I(M;B)$ of all finite input ensembles ($C^{(1)}(N)$ (55) is its least upper bound) and the set of coherent informations $I(A\rangle B)$ over all finite references and inputs ($Q(N)$ (71) is its least upper bound).
--   * Maximally entangled with Schmidt rank $|A|$: $|A|^{-1/2}\sum_ke_k\otimes f_k$, $(e_k)$ an orthonormal basis of $A$, $(f_k)$ orthonormal in $A'$.
--   * Erasure channel $N_p$ (p. 14) from $\mathbb C^d$ to $\mathbb C^{d+1}$ (erasure flag $|e\rangle$), Kraus operators $\sqrt{1-p}|i\rangle\langle i|$, $\sqrt p|e\rangle\langle i|$; $h(x)=\log[pd^{1-x}+(1-p)d^{x-1}]$ (111); $Q(N_p)=(1-2p)_+\log d$ (quoted from [45], p. 14).
--   * $g(1)=0$, $g(2)=0.563$, $g(d)=\log^2d$ for $d\ge3$ (A28).
--
--   **Formalization Note.** The message count is an integer $M$ with $R=\log M/n$, so $e^{-nR}=1/M$; $|A|=|S|=M$ is forced by (75). $C^{(1)}$ and $Q$ are used through least-upper-bound hypotheses on these sets, so no real supremum of an unbounded set enters.
-- source:
--   N. Sharma and N. A. Warsi, On the strong converses for the quantum channel capacity theorems, arXiv:1205.1712v3, Sec. III A, Eqs. (28)-(30), p. 6; Eqs. (49), (52), p. 8; Eq. (55), p. 9; Sec. IV A, Eqs. (66)-(71), pp. 10-11; Eqs. (83)-(84), p. 12; Sec. IV D, p. 14, Eq. (111), p. 15; Eq. (A28), p. 20

import Mathlib
import Definitions.hex_47.hex_49.Def_RegChannelRenyi_Quantum
import Definitions.hex_ef.hex_79.Def_UnifiedStrongConverse_Basic

set_option autoImplicit false

open Matrix MatrixMap RegChannelRenyi
open scoped ComplexOrder Kronecker

noncomputable section

open Classical

namespace UnifiedStrongConverse

/-!
# Codes for classical and quantum information over a quantum channel

Sharma–Warsi, arXiv:1205.1712v3, Sec. III A (p. 6, Eqs. (28)-(30)), Eq. (52) (p. 8),
Sec. IV A (pp. 10-11, Eqs. (66)-(70)).

A channel `N : A' → B` is a linear map `MatrixMap a' b ℂ` with `IsCPTP N`; `n` independent uses
are `tensorPow N n : MatrixMap (Fin n → a') (Fin n → b) ℂ`.  A code is defined for one use of an
arbitrary channel; an `n`-use code is a code for `tensorPow N n` (systems `Fin n → a'`,
`Fin n → b`).  The message set `{1, …, e^{nR}}` has `M` elements, `M ≥ 1` an integer, and the rate
is `R = log M / n` (natural logarithm), so `e^{−nR} = 1/M`.
-/

variable {a b : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]

/-- A code for classical information over one use of a channel `a → b` with `M` messages
(Sec. III A, p. 6): a randomized encoder `P_{X|S}` into the finite alphabet `X`, signal states
`ρ_x ∈ S(H_a)`, a POVM `{Λ_y}_{y ∈ Y}` on `b`, and a randomized decoder `P_{Ŝ|Y}`. -/
structure CQCode (M : ℕ) (X Y : Type) [Fintype X] [Fintype Y] (a b : Type) [Fintype a]
    [DecidableEq a] [Fintype b] [DecidableEq b] where
  /-- encoder `P_{X|S}(x|s)` -/
  enc : Fin M → X → ℝ
  /-- signal states `ρ_x` -/
  sig : X → Matrix a a ℂ
  /-- POVM elements `Λ_y` -/
  povm : Y → Matrix b b ℂ
  /-- decoder `P_{Ŝ|Y}(s|y)` -/
  dec : Y → Fin M → ℝ
  enc_prob : ∀ s, IsProbVec (enc s)
  sig_density : ∀ x, IsDensity (sig x)
  povm_psd : ∀ y, (povm y).PosSemidef
  povm_sum : ∑ y, povm y = 1
  dec_prob : ∀ y, IsProbVec (dec y)

variable {M : ℕ} {X Y : Type} [Fintype X] [Fintype Y]

/-- Input distribution `P_X(x) = (1/M) Σ_s P_{X|S}(x|s)` (S uniform). -/
def CQCode.inputDist (C : CQCode M X Y a b) (x : X) : ℝ :=
  (1 / (M : ℝ)) * ∑ s, C.enc s x

/-- The channel-output cq state `ρ^{MB} = Σ_x P_X(x)|x⟩⟨x| ⊗ N(ρ_x)` (Eqs. (28)-(29)). -/
def CQCode.cqOut (C : CQCode M X Y a b) (N : MatrixMap a b ℂ) : Matrix (X × b) (X × b) ℂ :=
  cqState C.inputDist (fun x => N (C.sig x))

/-- Average error probability `Pr{S ≠ Ŝ} = 1 − (1/M) Σ_{s,x,y} P_{X|S}(x|s) Tr(Λ_y N(ρ_x)) P_{Ŝ|Y}(s|y)`
(Eq. (30)); the code is an `(n, R, ε)` code when this is `≤ ε`. -/
def CQCode.errorProb (C : CQCode M X Y a b) (N : MatrixMap a b ℂ) : ℝ :=
  1 - (1 / (M : ℝ)) * ∑ s, ∑ x, ∑ y, C.enc s x * (C.povm y * N (C.sig x)).trace.re * C.dec y s

/-- Unentangled inputs (Eq. (52)): an `n`-use code over the alphabet `X₁^n` whose induced input
ensemble is the i.i.d. product of the single-letter ensemble `{P(x), ρ_x}`:
`P_X(x^n) = ∏_i P(x_i)` and `ρ_{x^n} = ⊗_i ρ_{x_i}` whenever `P_X(x^n) > 0`. -/
def CQCode.IsIIDEnsemble {n : ℕ} {X₁ a' b' : Type} [Fintype X₁] [DecidableEq X₁] [Fintype a']
    [DecidableEq a'] [Fintype b'] [DecidableEq b']
    (C : CQCode M (Fin n → X₁) Y (Fin n → a') (Fin n → b')) (P : X₁ → ℝ)
    (ρ : X₁ → Matrix a' a' ℂ) : Prop :=
  (∀ xs : Fin n → X₁, C.inputDist xs = ∏ i, P (xs i)) ∧
    ∀ xs : Fin n → X₁, 0 < ∏ i, P (xs i) → C.sig xs = prodState (fun i => ρ (xs i))

/-- The maximally entangled state `φ^{AS} = |φ⟩⟨φ|`, `|φ⟩ = M^{-1/2} Σ_i |i⟩_A|i⟩_S`, on
`Fin M × Fin M` (Sec. IV A; `S` maximally mixed, `|A| = |S| = M`). -/
def maxEnt (M : ℕ) : Matrix (Fin M × Fin M) (Fin M × Fin M) ℂ :=
  Matrix.of fun p q => if p.1 = p.2 ∧ q.1 = q.2 then (1 / (M : ℂ)) else 0

/-- A code for quantum information over one use of a channel `a → b` with `|S| = M`
(Sec. IV A, pp. 10-11): a CPTP encoder `E^{S → a}` and a CPTP decoder `T^{b → Ŝ}`, `Ŝ ≅ S`. -/
structure QCode (M : ℕ) (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] where
  /-- encoder `E^{S→A'}` -/
  enc : MatrixMap (Fin M) a ℂ
  /-- decoder `T^{B→Ŝ}` -/
  dec : MatrixMap b (Fin M) ℂ
  enc_cptp : IsCPTP enc
  dec_cptp : IsCPTP dec

/-- The encoded channel input `ρ^{AA'} = (id_A ⊗ E)(φ^{AS})` (Eq. (67)). -/
def QCode.input (C : QCode M a b) : Matrix (Fin M × a) (Fin M × a) ℂ :=
  idTensor (Fin M) C.enc (maxEnt M)

/-- The channel output `ρ^{AB} = (id_A ⊗ N ∘ E)(φ^{AS})` (Eq. (68)). -/
def QCode.output {b' : Type} [Fintype b'] [DecidableEq b'] (C : QCode M a b)
    (N : MatrixMap a b' ℂ) : Matrix (Fin M × b') (Fin M × b') ℂ :=
  idTensor (Fin M) N C.input

/-- The fidelity `F(φ^{AS}, ρ^{AŜ}) = ⟨φ|ρ^{AŜ}|φ⟩ = Tr φ ρ^{AŜ}` of the decoded state
`ρ^{AŜ} = (id_A ⊗ T ∘ N ∘ E)(φ)` (Eqs. (69)-(70)); an `(n, R, 1 − F)` code has fidelity `≥ F`. -/
def QCode.fidelity (C : QCode M a b) (N : MatrixMap a b ℂ) : ℝ :=
  (maxEnt M * idTensor (Fin M) C.dec (C.output N)).trace.re

/-- Classical `E_0(s, N){P_X, ρ_x} = −log Tr (Σ_x P_X(x) [N(ρ_x)]^{1/(s+1)})^{s+1}` (Eq. (49)). -/
def E0c {X₁ : Type} [Fintype X₁] (s : ℝ) (N : MatrixMap a b ℂ) (P : X₁ → ℝ)
    (ρ : X₁ → Matrix a a ℂ) : ℝ :=
  -Real.log (mpow (∑ x, ((P x : ℝ) : ℂ) • mpow (N (ρ x)) (1 / (s + 1))) (s + 1)).trace.re

/-- The function `g(s) = −log Tr [Tr_A (σ^{AB})^{1/(1+s)}]^{s+1}` of Theorem 5 (Eq. (84)) for a
bipartite state `σ^{AB}` (the formula, read for every `s > −1`). -/
def gExp {r : Type} [Fintype r] [DecidableEq r] (σ : Matrix (r × b) (r × b) ℂ) (s : ℝ) : ℝ :=
  -Real.log (mpow (ptrA (mpow σ (1 / (1 + s)))) (s + 1)).trace.re

/-- Quantum `E_0(s, N)_ρ = −log Tr [Tr_A (N(ρ^{AA'}))^{1/(1+s)}]^{s+1}` (Eq. (83)), for a state
`ρ^{AA'}` with a finite reference `A = r`. -/
def E0q {r : Type} [Fintype r] [DecidableEq r] (s : ℝ) (N : MatrixMap a b ℂ)
    (ρ : Matrix (r × a) (r × a) ℂ) : ℝ :=
  gExp (idTensor r N ρ) s

/-- The set of Holevo quantities `I(M;B)_ρ` of the cq states `Σ_x P(x)|x⟩⟨x| ⊗ N(ρ_x)` over all
finite input ensembles; `C^(1)(N)` (Eq. (55)) is its least upper bound. -/
def holevoSet (N : MatrixMap a b ℂ) : Set ℝ :=
  {I | ∃ (k : ℕ) (P : Fin k → ℝ) (ρ : Fin k → Matrix a a ℂ), IsProbVec P ∧
    (∀ x, IsDensity (ρ x)) ∧ I = mutualInfo (cqState P (fun x => N (ρ x)))}

/-- The set of coherent informations `I(A⟩B)_σ`, `σ^{AB} = (id_A ⊗ N)(ρ^{AA'})`, over all finite
references `A = Fin k` and states `ρ^{AA'}`; `Q(N)` (Eq. (71)) is its least upper bound. -/
def cohInfoSet (N : MatrixMap a b ℂ) : Set ℝ :=
  {I | ∃ (k : ℕ) (ρ : Matrix (Fin k × a) (Fin k × a) ℂ), IsDensity ρ ∧
    I = coherentInfo (idTensor (Fin k) N ρ)}

/-- `ψ` is maximally entangled between `A` and `A'` with Schmidt rank `|A|`:
`ψ = |ψ⟩⟨ψ|`, `|ψ⟩ = |A|^{-1/2} Σ_k e_k ⊗ f_k` for an orthonormal basis `(e_k)` of `ℂ^A` and an
orthonormal family `(f_k)` in `ℂ^{A'}` (Sec. IV D, p. 14). -/
def IsMaxEntangled {r : Type} [Fintype r] [DecidableEq r] (ψ : Matrix (r × a) (r × a) ℂ) : Prop :=
  ∃ (e : Fin (Fintype.card r) → r → ℂ) (f : Fin (Fintype.card r) → a → ℂ),
    (∀ k l, star (e k) ⬝ᵥ e l = if k = l then 1 else 0) ∧
    (∀ k l, star (f k) ⬝ᵥ f l = if k = l then 1 else 0) ∧
    ψ = pureState (fun z : r × a =>
      ((Real.sqrt (Fintype.card r))⁻¹ : ℂ) * ∑ k, e k z.1 * f k z.2)

/-- The quantum erasure channel `N_p^{A'→B}` (Sec. IV D, p. 14) on `A' = ℂ^d`,
`B = ℂ^{Option (Fin d)}` (`|B| = d + 1`, erasure flag `|e⟩ = |none⟩`), with Kraus operators
`√(1−p)|i⟩_B⟨i|_{A'}` and `√p|e⟩_B⟨i|_{A'}`, `i = 1, …, d`. -/
def erasureChannel (d : ℕ) (p : ℝ) : MatrixMap (Fin d) (Option (Fin d)) ℂ :=
  MatrixMap.of_kraus
    (fun k : Bool × Fin d =>
      if k.1 then ((Real.sqrt (1 - p) : ℝ) : ℂ) • Matrix.single (some k.2) k.2 (1 : ℂ)
      else ((Real.sqrt p : ℝ) : ℂ) • Matrix.single none k.2 (1 : ℂ))
    (fun k : Bool × Fin d =>
      if k.1 then ((Real.sqrt (1 - p) : ℝ) : ℂ) • Matrix.single (some k.2) k.2 (1 : ℂ)
      else ((Real.sqrt p : ℝ) : ℂ) • Matrix.single none k.2 (1 : ℂ))

/-- `h(x) = log[p d_A^{1−x} + (1−p) d_A^{x−1}]` (Eq. (111)). -/
def erasureH (d : ℕ) (p x : ℝ) : ℝ :=
  Real.log (p * (d : ℝ) ^ (1 - x) + (1 - p) * (d : ℝ) ^ (x - 1))

/-- `Q(N_p) = (1 − 2p)_+ log d_A`, the single-letter quantum capacity of the erasure channel
quoted from [45] (p. 14), used as a closed form. -/
def erasureQ (d : ℕ) (p : ℝ) : ℝ :=
  max (1 - 2 * p) 0 * Real.log d

/-- The function `g` of Lemma 9 (Eq. (A28)): `g(1) = 0`, `g(2) = 0.563`, `g(d) = log² d` for
`d ≥ 3` (natural log); `g(0) := 0` is never used. -/
def gL9 (d : ℕ) : ℝ :=
  if d ≤ 1 then 0 else if d = 2 then 0.563 else Real.log d ^ 2

end UnifiedStrongConverse


