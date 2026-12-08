-- Prove2me | Definitions.hex_8d.hex_8a.Def_FBConverseQC_Codes
-- name    : FBConverseQC_Codes
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T09:20:24.48189+00:00
-- url     : https://prove2.me/theorems/8d8aaa15-c9ae-582c-a207-5ab4a78d860f
-- title:
--   Entanglement-assisted and unassisted codes, success probability, average input and $(M,\epsilon,\rho_A)$ codes
-- statement:
--   * **Definition 8**: an entanglement-assisted code of size $M$ consists of finite systems $A_E,B_E$ in a state $\Psi_{A_EB_E}$, encoding operations $\mathcal C(w)_{A|A_E}$ for $w\in\{1,\dots,M\}$ and a decoding POVM $\{D(\hat w)_{B_EB}\}_{\hat w}$ on $B_EB$.
--   * **Definition 9**: an unassisted code: input states $\rho(w)_A$ and a decoding POVM $\{D(\hat w)_B\}$ on $B$.
--   * A **source** $S$ is a probability vector on the messages (34); $S_M$ is uniform. With channel $\mathcal E$, $\Pr(\hat W=W|\mathcal E,Z,S)=\sum_wS(w)\,\mathrm{Tr}\,D(w)\,\xi(w)$, $\xi(w)=(\mathrm{id}_{B_E}\otimes\mathcal E)(\mathcal C(w)\otimes\mathrm{id}_{B_E})(\Psi)$; the average channel input is $\rho_A=\sum_wS(w)\,\mathcal C(w)(\mathrm{Tr}_{B_E}\Psi)$ (Fig. 1). For an unassisted code, $\sum_wS(w)\mathrm{Tr}\,D(w)\mathcal E(\rho(w))$ and $\sum_wS(w)\rho(w)$.
--   * **Definition 10**: an $(M,\epsilon,\rho_A)$ code for $\mathcal E$ has error probability $1-\Pr(\hat W=W|\mathcal E,Z,S_M)\le\epsilon$ and average input $\rho_A$ for $S_M$.
--
--   **Formalization Note** Messages are $\mathrm{Fin}\,M$; the shared state may be any state of $A_EB_E$ (mixed allowed, as in the paper's proof, which purifies it). The optimal sizes $M_\epsilon$, $M^E_\epsilon$ ("the largest $M$") are not defined: every theorem is stated for each code, which is equivalent and avoids a supremum of an unbounded set of naturals.
-- source:
--   Matthews, Wehner, Finite blocklength converse bounds for quantum channels, arXiv:1210.4722v2, Section II C, Definitions 8-10, Eqs. (34)-(35), Fig. 1, pp. 4-5

import Mathlib
import Definitions.hex_89.hex_b9.Def_FBConverseQC_Operations

open Matrix
open scoped ComplexOrder Kronecker

noncomputable section

namespace FBConverseQC

/-!
# Entanglement-assisted and unassisted codes

Matthews, Wehner, arXiv:1210.4722v2, Section II C (pp. 4-5): Definitions 8-10, Eqs. (34)-(35),
Fig. 1.

* An entanglement-assisted code of size `M` (Definition 8): finite systems `A_E` (sender) and
  `B_E` (receiver) in a (possibly mixed) state `Ψ_{A_E B_E}`, encoding operations
  `C(w)_{A|A_E} ∈ ops(A_E → A)` for the messages `w ∈ {1, …, M}` (`Fin M`), and a decoding POVM
  `{D(ŵ)_{B_E B}}_{ŵ ∈ Fin M}` on `B_E B`.
* An unassisted code (Definition 9): `A_E, B_E` trivial, i.e. input states `ρ(w)_A` and a decoding
  POVM on `B`.
* A source `S` is a probability vector on the messages (34); `S_M` is uniform.
* With channel `E`, `Pr(Ŵ = W | E, Z, S) = Σ_w S(w) Tr D(w)_{B_E B} ξ(w)_{B_E B}` where
  `ξ(w) = (id_{B_E} ⊗ E_{B|A})(C(w) ⊗ id_{B_E})(Ψ)`, and the average channel input is
  `ρ_A = Σ_w S(w) C(w)(Tr_{B_E} Ψ)` (Fig. 1).
* An `(M, ϵ, ρ_A)` code for `E` (Definition 10): error probability `≤ ϵ` for `S_M` and average
  input `ρ_A` for `S_M`.
-/

variable {a b ae be : Type} [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
  [Fintype ae] [DecidableEq ae] [Fintype be] [DecidableEq be]

/-- Definition 8: an entanglement-assisted code of size `M` for input `A = a`, output `B = b`,
with shared systems `A_E = ae`, `B_E = be`. -/
structure EACode (a b ae be : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b]
    [Fintype ae] [DecidableEq ae] [Fintype be] [DecidableEq be] (M : ℕ) where
  /-- The shared state `Ψ_{A_E B_E}`. -/
  Ψ : Matrix (ae × be) (ae × be) ℂ
  hΨ : IsState Ψ
  /-- The encoding operations `C(w)_{A|A_E}`. -/
  enc : Fin M → QMap ae a
  henc : ∀ w, IsCPTP (enc w)
  /-- The decoding POVM `{D(ŵ)_{B_E B}}` on `B_E B`. -/
  dec : Fin M → Matrix (be × b) (be × b) ℂ
  hdec : IsPOVM dec

/-- Definition 9: an unassisted code of size `M`: input states `ρ(w)_A` and a decoding POVM
`{D(ŵ)_B}` on the channel output `B`. -/
structure UCode (a b : Type) [Fintype a] [DecidableEq a] [Fintype b] [DecidableEq b] (M : ℕ) where
  /-- The input states `ρ(w)_A`. -/
  inp : Fin M → Matrix a a ℂ
  hinp : ∀ w, IsState (inp w)
  /-- The decoding POVM `{D(ŵ)_B}`. -/
  dec : Fin M → Matrix b b ℂ
  hdec : IsPOVM dec

/-- A source `S` on `M` messages (34): a probability vector. -/
def IsSource {M : ℕ} (S : Fin M → ℝ) : Prop :=
  (∀ w, 0 ≤ S w) ∧ ∑ w, S w = 1

/-- The source `S_M` with `M` equiprobable messages, `S_M(w) = 1/M`. -/
def uniformSource (M : ℕ) : Fin M → ℝ := fun _ => 1 / (M : ℝ)

namespace EACode

variable {M : ℕ}

/-- The state `ξ(w)_{B_E B}` of `B_E B` after encoding message `w` and one use of `E`. -/
def outState (C : EACode a b ae be M) (E : QMap a b) (w : Fin M) : Matrix (be × b) (be × b) ℂ :=
  reindexMap (Equiv.prodComm b be) (tensorMap (E ∘ₗ C.enc w) LinearMap.id C.Ψ)

/-- `Pr(Ŵ = W | E, Z, S) = Σ_w S(w) Tr D(w) ξ(w)` (success probability). -/
def successProb (C : EACode a b ae be M) (E : QMap a b) (S : Fin M → ℝ) : ℝ :=
  ∑ w, S w * (C.dec w * C.outState E w).trace.re

/-- The average channel input `ρ_A = Σ_w S(w) C(w)(Tr_{B_E} Ψ)` (Fig. 1). -/
def avgInput (C : EACode a b ae be M) (S : Fin M → ℝ) : Matrix a a ℂ :=
  ∑ w, (S w : ℂ) • C.enc w (ptraceRight ae be C.Ψ)

/-- Definition 10: `C` is an `(M, ϵ, ρ_A)` entanglement-assisted code for `E`:
`Pr(Ŵ ≠ W | E, Z, S_M) ≤ ϵ` and the average input for `S_M` is `ρ_A`. -/
def IsCodeFor (C : EACode a b ae be M) (E : QMap a b) (ϵ : ℝ) (ρ : Matrix a a ℂ) : Prop :=
  1 - C.successProb E (uniformSource M) ≤ ϵ ∧ C.avgInput (uniformSource M) = ρ

end EACode

namespace UCode

variable {M : ℕ}

/-- `Pr(Ŵ = W | E, Z, S) = Σ_w S(w) Tr D(w)_B E(ρ(w)_A)`. -/
def successProb (C : UCode a b M) (E : QMap a b) (S : Fin M → ℝ) : ℝ :=
  ∑ w, S w * (C.dec w * E (C.inp w)).trace.re

/-- The average channel input `ρ_A = Σ_w S(w) ρ(w)_A`. -/
def avgInput (C : UCode a b M) (S : Fin M → ℝ) : Matrix a a ℂ :=
  ∑ w, (S w : ℂ) • C.inp w

/-- Definition 10: `C` is an `(M, ϵ, ρ_A)` unassisted code for `E`. -/
def IsCodeFor (C : UCode a b M) (E : QMap a b) (ϵ : ℝ) (ρ : Matrix a a ℂ) : Prop :=
  1 - C.successProb E (uniformSource M) ≤ ϵ ∧ C.avgInput (uniformSource M) = ρ

end UCode

end FBConverseQC


