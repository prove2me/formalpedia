-- Prove2me | Definitions.hex_d3.hex_2d.Def_UnivCorrDetect_EACode
-- name    : UnivCorrDetect_EACode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:53.993317+00:00
-- url     : https://prove2.me/theorems/d32d6589-ce9e-5726-a5c8-2bed70542efc
-- title:
--   Definition 15 — entanglement-assisted classical communication code and its error (89)
-- statement:
--   A code for $n$ uses of a channel $N:\mathcal D(\mathcal H_A)\to\mathcal D(\mathcal H_B)$ with $M$ messages is a tuple $(\theta_{EC},\{\mathcal E^m_{E\to A^n}\}_m,\{\Lambda^m_{B^nC}\}_m)$. Here $\theta_{EC}$ is a shared state (Alice holds $E$, Bob holds $C$; the code chooses their finite dimensions), the $\mathcal E^m:\mathcal D(\mathcal H_E)\to\mathcal D(\mathcal H_A^{\otimes n})$ are CPTP encoders, and $\{\Lambda^m\}$ is a decoding POVM on $\mathcal H_B^{\otimes n}\otimes\mathcal H_C$. The error of message $m$ (Eq. (89)) is $1-\operatorname{Tr}[\Lambda^m(N^{\otimes n}\circ\mathcal E^m)(\theta_{EC})]$, with the identity on $C$.
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Definition 15, p. 16

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic

/-!
# Entanglement-assisted classical communication codes (Definition 15)

arXiv:2609.29954v1, Definition 15 (p. 16), Eq. (89).

A code for `N^{⊗n}` with `M` messages is a tuple `(θ_{EC}, {E^m_{E→A^n}}_m, {Λ^m_{B^nC}}_m)`: a
shared state `θ_{EC}` (Alice holds `E`, Bob holds `C`; the code chooses the finite registers, of
dimensions `dE`, `dC`), CPTP encoders `E^m : D(H_E) → D(H_A^{⊗n})` (published `WildeQIT.QChannel`)
and a decoding POVM `{Λ^m}` on `B^n ⊗ C`. The error of message `m` is
`1 − Tr[Λ^m (N^{⊗n} ∘ E^m)(θ_{EC})]`, the identity acting on `C`.
-/

namespace UnivCorrDetect

open Matrix

/-- An entanglement-assisted code for `n` uses of a channel `A → B` with `M` messages
(Definition 15). -/
structure EACode (A B : Type) [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (n M : ℕ) where
  /-- Dimension of Alice's half `E` of the shared state. -/
  dE : ℕ
  /-- Dimension of Bob's half `C` of the shared state. -/
  dC : ℕ
  /-- The shared state `θ_{EC}`. -/
  θ : Matrix (Fin dE × Fin dC) (Fin dE × Fin dC) ℂ
  θ_density : QAlgorithms.IsDensityMatrix θ
  /-- The encoders `E^m : D(H_E) → D(H_A^{⊗n})`. -/
  enc : Fin M → WildeQIT.QChannel (Fin dE) (Fin n → A)
  /-- The decoding POVM `{Λ^m}` on `B^n ⊗ C`. -/
  dec : Fin M → Matrix ((Fin n → B) × Fin dC) ((Fin n → B) × Fin dC) ℂ
  dec_povm : IsPOVM dec

variable {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B] {n M : ℕ}

/-- The error of message `m` over `N^{⊗n}` (Eq. (89)): `1 − Tr[Λ^m (N^{⊗n} ∘ E^m)(θ_{EC})]`. -/
noncomputable def EACode.error (code : EACode A B n M) (N : WildeQIT.QChannel A B)
    (m : Fin M) : ℝ :=
  1 - (code.dec m * chanTensorPowApplyId N n (chanApplyId (code.enc m) code.θ)).trace.re

end UnivCorrDetect


