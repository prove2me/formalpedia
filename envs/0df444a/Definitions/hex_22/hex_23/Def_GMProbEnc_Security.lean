-- Prove2me | Definitions.hex_22.hex_23.Def_GMProbEnc_Security
-- name    : GMProbEnc_Security
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:19:23.42071+00:00
-- url     : https://prove2.me/theorems/22238822-ace7-5cd9-aa9d-3b418183765d
-- title:
--   Polynomial security and semantic security of public key cryptosystems
-- statement:
--   **Polynomial security** (Section 5.1, p. 283). A $k$-line-tapper is a circuit with one output on inputs $(E,\alpha)$; $p_j^E$ is the probability (over $\alpha\in E(m_j)$, for fixed $E$) that it outputs 1; it $P$-distinguishes $m_1$ from $m_2$ w.r.t. $E$ if $|p_1^E-p_2^E|>1/P(k)$. A $k$-message-finder is a circuit with $2l_k$ outputs on input $E$, read as $m_1,m_2$. $\Pi$ is **polynomially secure w.r.t. $MG$** if for all polynomials $Q,P_1,P_2$ and every sequence $T=\{T_k\}$ of line-tappers with less than $Q(k)$ gates, the size $s_k^T$ of a minimum message-finder that with probability greater than $1/P_1(k)$ over $E\in\Pi(k,MG)$ outputs $m_1,m_2\in M_k$ such that $T_k$ $P_2$-distinguishes $m_1$ from $m_2$ grows faster than any polynomial in $k$. $\Pi$ is **polynomially secure** if this holds for every message generator.
--
--   **Semantic security** (Section 5.2, p. 287). For a family $f_{MG}=\{f_E:M_k\to V\}$ of arbitrary functions let $p_E=\max_v\sum_{m\in f_E^{-1}(v)}p_m$. A circuit $C$ on inputs $E$ and $\alpha\in E(m)$, outputting a string $y$, **$(P,Q,k)$-computes $f_{MG}$ from $\Pi$** if $\Pr(y=f_E(m)\mid m\in M_k,\alpha\in E(m))>p_E+1/Q(k)$ for all $E$ in a set of probability at least $1/P(k)$. $\Pi$ is **semantically secure** if for all $MG$, all $f_{MG}$ and all polynomials $P,Q$, the size of a smallest such circuit grows faster than any polynomial in $k$.
--
--   **Formalization Note** The notions take the index set $N'$ of the parameters $k$ (all of $\mathbb N$ for a general PKC, the UTP's $N'$ for a PPKC). Adversaries read $E$ and $\alpha$ in a self-delimiting code. Since $M_k$ is finite the maximum $p_E$ is attained, so "$>p_E+1/Q(k)$" is written "$>\Pr[f_E(m)=v]+1/Q(k)$ for every $v$".
-- source:
--   Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Section 5.1, p. 283; Section 5.2, p. 287

import Mathlib
import Definitions.hex_64.hex_51.Def_GMProbEnc_PKC

set_option autoImplicit false

open Polynomial

noncomputable section

namespace GMProbEnc

/-! # Polynomial security and semantic security
(Goldwasser and Micali, J. Comput. Syst. Sci. 28 (1984), Section 5.1, p. 283; Section 5.2,
p. 287) -/

open PPADSIS.SubexpSIS

/-- The input of a line-tapper or of a semantic-security adversary: the description `e` of the
encryption algorithm, then the ciphertext `α`, both in the published self-delimiting code
`encStr` (a circuit with `n` inputs reads the first `n` bits, padded with `0`). -/
def advInput (e α : List Bool) : List Bool := encStr e ++ encStr α

/-- A **k-line-tapper** (p. 283): a circuit with one Boolean output on inputs `(E, α)`. -/
abbrev LineTapper : Type := Σ n : ℕ, Circuit n 1

/-- `p_j^E`: the probability (over `α ∈ E(m)`, for the fixed `E` described by `e`) that the
line-tapper outputs `1`. -/
def tapProb (Pk : PKC) (T : LineTapper) (e m : List Bool) : ℝ :=
  prob (Pk.encLaw e m) fun α => T.2.bit (advInput e α) = true

/-- `T` **`P`-distinguishes `m₁` from `m₂` with respect to `E`** (p. 283):
`|p₁^E − p₂^E| > 1/P(k)`. -/
def Distinguishes (Pk : PKC) (k : ℕ) (T : LineTapper) (P : ℕ[X]) (e m₁ m₂ : List Bool) : Prop :=
  |tapProb Pk T e m₁ - tapProb Pk T e m₂| > recip P k

/-- A **k-message-finder** for messages of length `l` (p. 283): a circuit with `2l` Boolean outputs
on input `E`, read as the two messages `m₁` (first `l` outputs) and `m₂` (last `l` outputs). -/
abbrev MsgFinder (l : ℕ) : Type := Σ n : ℕ, Circuit n (l + l)

/-- The message-finder `F` **succeeds** against the line-tapper `T` (p. 283): with probability
greater than `1/P₁(k)` over `E ∈ Π(k, MG)`, on input `E` it outputs two messages `m₁, m₂ ∈ M_k` such
that `T` `P₂`-distinguishes `m₁` from `m₂` with respect to `E`. -/
def FinderSucceeds (Pk : PKC) (MG : MsgGen) (k : ℕ) (T : LineTapper) (P₁ P₂ : ℕ[X])
    (F : MsgFinder (MG.len.eval k)) : Prop :=
  prob (Pk.keyLaw k) (fun e =>
      let out := F.2.evalStr (encStr e)
      let m₁ := out.take (MG.len.eval k)
      let m₂ := out.drop (MG.len.eval k)
      m₁ ∈ (MG.law k).support ∧ m₂ ∈ (MG.law k).support ∧ Distinguishes Pk k T P₂ e m₁ m₂)
    > recip P₁ k

/-- **`Π` is polynomially secure with respect to `MG`** (p. 283) on the parameters `k ∈ N'`: for all
polynomials `Q, P₁, P₂` and every sequence `T = {T_k}` of line-tappers with less than `Q(k)` gates,
the size `s_k^T` of a minimum message-finder that succeeds grows faster than any polynomial in `k`:
for every polynomial `R`, for all sufficiently large `k ∈ N'`, every succeeding message-finder has
more than `R(k)` gates (no succeeding finder counts as `s_k^T = ∞`). -/
def PolySecureWrt (N' : Set ℕ) (Pk : PKC) (MG : MsgGen) : Prop :=
  ∀ Q P₁ P₂ : ℕ[X], PosPoly P₁ → PosPoly P₂ →
    ∀ T : ℕ → LineTapper, (∀ k, (T k).2.size < Q.eval k) →
      ∀ R : ℕ[X], EventuallyIn N' fun k =>
        ∀ F : MsgFinder (MG.len.eval k), FinderSucceeds Pk MG k (T k) P₁ P₂ F → R.eval k < F.2.size

/-- **`Π` is polynomially secure** (p. 283): for any message generator `MG`, `Π` (on inputs `k` and
`MG`, here `Π MG`) is polynomially secure with respect to `MG`. -/
def PolySecure (N' : Set ℕ) (Pk : MsgGen → PKC) : Prop :=
  ∀ MG : MsgGen, MG.IsMG → PolySecureWrt N' (Pk MG) MG

/-- The probability `Prob(y = f_E(m) | m ∈ M_k, α ∈ E(m))` that the circuit `C`, on inputs `E`
(described by `e`) and `α ∈ E(m)`, outputs the string `y = f_E(m)`; `m` is drawn from `MG[k]`. -/
def semSuccess (Pk : PKC) (MG : MsgGen) (k : ℕ) (f : List Bool → List Bool) (C : AnyCircuit)
    (e : List Bool) : ℝ :=
  prob ((MG.law k).bind fun m => (Pk.encLaw e m).map fun α => (m, α))
    fun mα => C.2.2.evalStr (advInput e mα.2) = f mα.1

/-- `C` **`(P, Q, k)`-computes `f_MG` from `Π`** (p. 287), where `f k e` is the function `f_E` of the
encryption algorithm described by `e`: there is a set `S` of encryption algorithms of probability at
least `1/P(k)` such that for every `E ∈ S`,
`Prob(y = f_E(m)) > p_E + 1/Q(k)`, `p_E = max_v ∑_{m ∈ f_E^{-1}(v)} p_m`. The maximum is attained
(`M_k` is finite), so `> p_E + 1/Q(k)` is written as `> Pr[f_E(m) = v] + 1/Q(k)` for every `v`. -/
def SemComputes (Pk : PKC) (MG : MsgGen) (f : ℕ → List Bool → List Bool → List Bool) (P Q : ℕ[X])
    (k : ℕ) (C : AnyCircuit) : Prop :=
  ∃ S : Set (List Bool), prob (Pk.keyLaw k) (· ∈ S) ≥ recip P k ∧
    ∀ e ∈ S, e ∈ (Pk.keyLaw k).support →
      ∀ v : List Bool, prob (MG.law k) (fun m => f k e m = v) + recip Q k < semSuccess Pk MG k (f k e) C e

/-- **`Π` is semantically secure with respect to `MG`** (p. 287) on the parameters `k ∈ N'`: for every
family `f_MG = {f_E : M_k → V}` of functions (arbitrary, not necessarily computable; values are
strings, compared with the circuit's output string) and all polynomials `P, Q`, the size
`C_k^{P,Q}` of a smallest circuit that `(P, Q, k)`-computes `f_MG` from `Π` grows faster than any
polynomial in `k`. -/
def SemSecureWrt (N' : Set ℕ) (Pk : PKC) (MG : MsgGen) : Prop :=
  ∀ f : ℕ → List Bool → List Bool → List Bool, ∀ P Q : ℕ[X], PosPoly P → PosPoly Q →
    ∀ R : ℕ[X], EventuallyIn N' fun k =>
      ∀ C : AnyCircuit, SemComputes Pk MG f P Q k C → R.eval k < C.size

/-- **`Π` is semantically secure** (p. 287): for all message generators `MG`. -/
def SemSecure (N' : Set ℕ) (Pk : MsgGen → PKC) : Prop :=
  ∀ MG : MsgGen, MG.IsMG → SemSecureWrt N' (Pk MG) MG

end GMProbEnc


