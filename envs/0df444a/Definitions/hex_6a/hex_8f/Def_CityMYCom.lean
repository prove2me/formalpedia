-- Prove2me | Definitions.hex_6a.hex_8f.Def_CityMYCom
-- name    : CityMYCom
-- status  : Definition
-- author  : @axhoover
-- created : 2026-12-07T20:56:12.187673+00:00
-- url     : https://prove2.me/theorems/6a8fb204-f1d9-5b44-9563-9a5379ded135
-- title:
--   Morimae–Yamakawa quantum commitment from single-copy pseudorandom states
-- statement:
--   The **Morimae–Yamakawa quantum bit commitment** (CRYPTO 2022) built from a state generator $k\mapsto\varphi_k\in\mathbb{C}^d$ with keys in $K$. Commitment register $\mathbb{C}^d$, reveal register $\mathbb{C}^{K}\oplus\mathbb{C}^d$:
--   $$\psi_0=|K|^{-1/2}\sum_k|\varphi_k\rangle|k\rangle,\qquad \psi_1=d^{-1/2}\sum_i|i\rangle|i\rangle.$$
--   The receiver holds $\mathbb{E}_k|\varphi_k\rangle\langle\varphi_k|$ (commit to $0$) or the maximally mixed state $1/d$ (commit to $1$). It builds on the canonical-commitment model `CityQCom` and the state-generator model `CityPRS`. `liftOne` views a one-copy operator on the one-copy register `Fin 1 → Fin d` of `CityPRS`.
-- source:
--   Morimae–Yamakawa, Quantum Commitments and Signatures without One-Way Functions, CRYPTO 2022, https://arxiv.org/abs/2112.06369

import Mathlib
import Definitions.hex_34.hex_62.Def_CityQCom
import Definitions.hex_4a.hex_14.Def_CityPRS

/-!
# Quantum commitments from single-copy pseudorandom states (Morimae–Yamakawa)

Builds on `CityQCom` (canonical commitments, hiding and honest binding, flavor conversion) and
`CityPRS` (state generators and the ideal Haar moment).

For a state generator `G : StateGen K d` (keys `K`, states `φ_k` on `ℂ^d`), the
Morimae–Yamakawa commitment (CRYPTO 2022) has commitment register `C = Fin d` and reveal register
`R = K ⊕ Fin d`:
* commit to `0`: `ψ₀ = |K|^{-1/2} ∑_k |φ_k⟩_C |k⟩_R`, so the receiver holds `𝔼_k |φ_k⟩⟨φ_k|`;
* commit to `1`: `ψ₁ = d^{-1/2} ∑_i |i⟩_C |i⟩_R`, so the receiver holds the maximally mixed
  state `1/d`.
Hiding is single-copy pseudorandomness of `G`; binding is statistical when `|K| ≪ d`.

`liftOne E` views an operator on one copy (`Fin d`) as an operator on `Fin 1 → Fin d`, the
one-copy register of `CityPRS`.
-/

namespace CityMYCom

open scoped BigOperators Matrix ComplexOrder

/-- The Morimae–Yamakawa commitment of a state generator. -/
noncomputable def myCom {K : Type} [Fintype K] {d : ℕ} (G : CityPRS.StateGen K d) :
    CityQCom.Commitment (Fin d) (K ⊕ Fin d) where
  ψ b p :=
    if b then
      (match p.2 with
        | Sum.inl _ => 0
        | Sum.inr i => if p.1 = i then ((Real.sqrt d : ℂ))⁻¹ else 0)
    else
      (match p.2 with
        | Sum.inl k => ((Real.sqrt (Fintype.card K) : ℂ))⁻¹ * G.φ k p.1
        | Sum.inr _ => 0)

/-- An operator on one copy, viewed on the `t = 1` copy register `Fin 1 → Fin d`. -/
def liftOne {d : ℕ} (E : Matrix (Fin d) (Fin d) ℂ) :
    Matrix (Fin 1 → Fin d) (Fin 1 → Fin d) ℂ :=
  fun x y => E (x 0) (y 0)

end CityMYCom


