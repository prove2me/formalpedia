-- Prove2me | Definitions.hex_ee.hex_bc.Def_UnivCorrDetect_GPCode
-- name    : UnivCorrDetect_GPCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:01.017885+00:00
-- url     : https://prove2.me/theorems/eebc377a-0709-501e-8070-12d99efe34f8
-- title:
--   Definition 19 — entanglement-assisted quantum Gel'fand–Pinsker code and its error (99)
-- statement:
--   The channel $N:\mathcal D(\mathcal H_A\otimes\mathcal H_S)\to\mathcal D(\mathcal H_B)$ has a state register $S$, half of a pure state $|\tau\rangle_{SS'}$ (given as a vector $\tau$; $\tau_{SS'}=|\tau\rangle\langle\tau|$) whose half $S'$ Alice holds. For $n$ uses the channel is $N^{\otimes n}$ and the state is $\tau^{\otimes n}$. A code with $M$ messages is a triple $(\theta_{EC},\{\mathcal E^m\}_m,\{\Lambda^m\}_m)$: a shared state $\theta_{EC}$ (Alice holds $E$, Bob holds $C$; the code chooses the dimensions), CPTP encoders $\mathcal E^m:\mathcal D(\mathcal H_E\otimes\mathcal H_{S'}^{\otimes n})\to\mathcal D(\mathcal H_A^{\otimes n})$, and a decoding POVM $\{\Lambda^m\}$ on $\mathcal H_B^{\otimes n}\otimes\mathcal H_C$. The error of message $m$ (Eq. (99)) is $1-\operatorname{Tr}[\Lambda^m(N^{\otimes n}\circ\mathcal E^m)(\theta_{EC}\otimes\tau^{\otimes n})]$. The encoder never touches $S^n$, and the identity acts on $C$.
--
--   **Formalization Note.** Definition 19 writes the shared state once as $\theta^{EB'}$ and then as $\theta_{EC}$; both denote the code's shared state.
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Definition 19, p. 18; Fig. 1, p. 19

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic

/-!
# Entanglement-assisted quantum Gel'fand–Pinsker codes (Definition 19)

arXiv:2609.29954v1, Definition 19 (p. 18), Eq. (99), and Fig. 1 (p. 19).

The channel `N : D(H_A ⊗ H_S) → D(H_B)` has a state register `S`, half of a pure state `|τ⟩_{SS'}`
whose other half `S'` Alice holds. For `n` uses the channel is `N^{⊗n}` on `(A S)^{⊗n}` and the
state is `τ^{⊗n}`. A code with `M` messages is a triple `(θ_{EC}, {E^m}_m, {Λ^m}_m)`: a shared state
`θ_{EC}` (Alice holds `E`, Bob holds `C`; the code chooses their dimensions), CPTP encoders
`E^m : D(H_E ⊗ H_{S'}^{⊗n}) → D(H_A^{⊗n})` and a decoding POVM `{Λ^m}` on `B^n ⊗ C`. The error of
message `m` is `1 − Tr[Λ^m (N^{⊗n} ∘ E^m)(θ_{EC} ⊗ τ^{⊗n})]`, the identity acting on `C`.
-/

namespace UnivCorrDetect

open Matrix

/-- The pure state `|τ⟩⟨τ|` of a vector `τ`. -/
def pureState {a : Type} (τ : a → ℂ) : Matrix a a ℂ := Matrix.of fun i j => τ i * star (τ j)

/-- An entanglement-assisted Gel'fand–Pinsker code for `n` uses of `N : A ⊗ S → B` with state
register `S` of `|τ⟩_{SS'}` and `M` messages (Definition 19). -/
structure GPCode (A S' B : Type) [Fintype A] [DecidableEq A] [Fintype S'] [DecidableEq S']
    [Fintype B] [DecidableEq B] (n M : ℕ) where
  /-- Dimension of Alice's half `E` of the shared state. -/
  dE : ℕ
  /-- Dimension of Bob's half `C` of the shared state. -/
  dC : ℕ
  /-- The shared state `θ_{EC}`. -/
  θ : Matrix (Fin dE × Fin dC) (Fin dE × Fin dC) ℂ
  θ_density : QAlgorithms.IsDensityMatrix θ
  /-- The encoders `E^m : D(H_E ⊗ H_{S'}^{⊗n}) → D(H_A^{⊗n})`. -/
  enc : Fin M → WildeQIT.QChannel (Fin dE × (Fin n → S')) (Fin n → A)
  /-- The decoding POVM `{Λ^m}` on `B^n ⊗ C`. -/
  dec : Fin M → Matrix ((Fin n → B) × Fin dC) ((Fin n → B) × Fin dC) ℂ
  dec_povm : IsPOVM dec

variable {A S S' B : Type} [Fintype A] [DecidableEq A] [Fintype S] [DecidableEq S]
  [Fintype S'] [DecidableEq S'] [Fintype B] [DecidableEq B] {n M : ℕ}

/-- `θ_{EC} ⊗ τ_{SS'}^{⊗n}` on the registers `(E ⊗ S'^n) ⊗ (C ⊗ S^n)`. -/
def gpInput {dE dC : ℕ} (θ : Matrix (Fin dE × Fin dC) (Fin dE × Fin dC) ℂ)
    (τ : Matrix (S × S') (S × S') ℂ) :
    Matrix ((Fin dE × (Fin n → S')) × (Fin dC × (Fin n → S)))
      ((Fin dE × (Fin n → S')) × (Fin dC × (Fin n → S))) ℂ :=
  Matrix.of fun i j => θ (i.1.1, i.2.1) (j.1.1, j.2.1) *
    ∏ k, τ (i.2.2 k, i.1.2 k) (j.2.2 k, j.1.2 k)

/-- Regroup `A^n ⊗ (C ⊗ S^n)` as `(A S)^n ⊗ C`, the input layout of `N^{⊗n} ⊗ id_C`. -/
def gpRegroup {dC : ℕ}
    (ρ : Matrix ((Fin n → A) × (Fin dC × (Fin n → S))) ((Fin n → A) × (Fin dC × (Fin n → S))) ℂ) :
    Matrix ((Fin n → A × S) × Fin dC) ((Fin n → A × S) × Fin dC) ℂ :=
  ρ.submatrix (fun i => (fun k => (i.1 k).1, (i.2, fun k => (i.1 k).2)))
    (fun i => (fun k => (i.1 k).1, (i.2, fun k => (i.1 k).2)))

/-- The error of message `m` (Eq. (99)) over `(N^{⊗n}, τ^{⊗n})`:
`1 − Tr[Λ^m (N^{⊗n} ∘ E^m)(θ_{EC} ⊗ τ^{⊗n})]` for a unit vector `τ` on `S ⊗ S'`. -/
noncomputable def GPCode.error (code : GPCode A S' B n M) (N : WildeQIT.QChannel (A × S) B)
    (τ : S × S' → ℂ) (m : Fin M) : ℝ :=
  1 - (code.dec m * chanTensorPowApplyId N n
    (gpRegroup (chanApplyId (code.enc m) (gpInput code.θ (pureState τ))))).trace.re

end UnivCorrDetect


