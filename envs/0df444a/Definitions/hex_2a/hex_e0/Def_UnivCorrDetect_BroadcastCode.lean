-- Prove2me | Definitions.hex_2a.hex_e0.Def_UnivCorrDetect_BroadcastCode
-- name    : UnivCorrDetect_BroadcastCode
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:17:43.567598+00:00
-- url     : https://prove2.me/theorems/2ae0e98b-ad77-5b70-b57e-568f02935491
-- title:
--   Definition 21 — entanglement-assisted code for an $L$-receiver quantum broadcast channel and its joint error (114)
-- statement:
--   A broadcast channel is $N:\mathcal D(\mathcal H_A)\to\mathcal D(\mathcal H_{B_1}\otimes\cdots\otimes\mathcal H_{B_L})$, and $n$ uses are $N^{\otimes n}$. A code with message sets $[M_1]\times\cdots\times[M_L]$ has three parts:
--
--   * a shared state $\theta_{E_lC_l}$ with each receiver $l$ (the sender holds $E_l$, receiver $l$ holds $C_l$; the code chooses the dimensions);
--   * a CPTP encoder $\mathcal E^{(m_1,\dots,m_L)}:\mathcal D(\mathcal H_{E_1}\otimes\cdots\otimes\mathcal H_{E_L})\to\mathcal D(\mathcal H_A^{\otimes n})$;
--   * for each receiver $l$, a POVM $\{\Lambda^{m_l}_{B_l^nC_l}\}_{m_l}$ on $\mathcal H_{B_l}^{\otimes n}\otimes\mathcal H_{C_l}$.
--
--   The decoding error of a message tuple $m$ is the joint error (Eq. (114))
--   $$1-\operatorname{Tr}\big[(\Lambda^{m_1}_{B_1C_1}\otimes\cdots\otimes\Lambda^{m_L}_{B_LC_L})(N^{\otimes n}\circ\mathcal E^{(m)})(\theta_{E_1C_1}\otimes\cdots\otimes\theta_{E_LC_L})\big].$$
-- source:
--   Kaito Watanabe, Takaya Matsuura, Ryuji Takagi, All you need is the universal correlation detector: A unified approach to universalize communication protocols over quantum channels, arXiv:2609.29954v1, Definition 21, pp. 21–22

import Mathlib
import Definitions.hex_65.hex_c1.Def_UnivCorrDetect_Basic

/-!
# Entanglement-assisted codes for an `L`-receiver quantum broadcast channel (Definition 21)

arXiv:2609.29954v1, Definition 21 (pp. 21–22), Eq. (114), and Fig. 2 (p. 22).

A broadcast channel is a channel `N : D(H_A) → D(H_{B_1} ⊗ ⋯ ⊗ H_{B_L})` (published
`WildeQIT.QChannel A (∀ l, B l)`); `n` uses are `N^{⊗n}`. A code with message sets
`[M_1] × ⋯ × [M_L]` is a tuple `(θ_{E_1C_1}, …, θ_{E_LC_L}, {E^{(m_1,…,m_L)}}, {Λ^{m_1}_{B_1C_1}}, …,
{Λ^{m_L}_{B_LC_L}})`: a shared state `θ_{E_lC_l}` with receiver `l` (the sender holds `E_l`, receiver
`l` holds `C_l`; the code chooses the dimensions), a CPTP encoder
`E^{(m)} : D(H_{E_1} ⊗ ⋯ ⊗ H_{E_L}) → D(H_A^{⊗n})` for each message tuple, and for each receiver
a POVM `{Λ^{m_l}_{B_l^nC_l}}_{m_l}` on `B_l^{⊗n} ⊗ C_l`. The decoding error (Eq. (114)) is the joint
error `1 − Tr[(Λ^{m_1} ⊗ ⋯ ⊗ Λ^{m_L}) (N^{⊗n} ∘ E^{(m)})(θ_{E_1C_1} ⊗ ⋯ ⊗ θ_{E_LC_L})]`.
-/

namespace UnivCorrDetect

open Matrix

/-- An entanglement-assisted code for `n` uses of an `L`-receiver broadcast channel `A → B_1⋯B_L`
with `M l` messages for receiver `l` (Definition 21). -/
structure BroadcastCode {L : ℕ} (A : Type) [Fintype A] [DecidableEq A] (B : Fin L → Type)
    [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)] (n : ℕ) (M : Fin L → ℕ) where
  /-- Dimension of the sender's half `E_l` of the state shared with receiver `l`. -/
  dE : Fin L → ℕ
  /-- Dimension of receiver `l`'s half `C_l`. -/
  dC : Fin L → ℕ
  /-- The shared states `θ_{E_lC_l}`. -/
  θ : ∀ l, Matrix (Fin (dE l) × Fin (dC l)) (Fin (dE l) × Fin (dC l)) ℂ
  θ_density : ∀ l, QAlgorithms.IsDensityMatrix (θ l)
  /-- The encoders `E^{(m_1,…,m_L)} : D(H_{E_1} ⊗ ⋯ ⊗ H_{E_L}) → D(H_A^{⊗n})`. -/
  enc : (∀ l, Fin (M l)) → WildeQIT.QChannel (∀ l, Fin (dE l)) (Fin n → A)
  /-- Receiver `l`'s decoding POVM `{Λ^{m_l}}` on `B_l^{⊗n} ⊗ C_l`. -/
  dec : ∀ l, Fin (M l) → Matrix ((Fin n → B l) × Fin (dC l)) ((Fin n → B l) × Fin (dC l)) ℂ
  dec_povm : ∀ l, IsPOVM (dec l)

variable {L : ℕ} {A : Type} [Fintype A] [DecidableEq A] {B : Fin L → Type}
  [∀ l, Fintype (B l)] [∀ l, DecidableEq (B l)] {n : ℕ} {M : Fin L → ℕ}

/-- The product `θ_{E_1C_1} ⊗ ⋯ ⊗ θ_{E_LC_L}` on the registers `(E_1 ⋯ E_L) ⊗ (C_1 ⋯ C_L)`. -/
def BroadcastCode.sharedState (code : BroadcastCode A B n M) :
    Matrix ((∀ l, Fin (code.dE l)) × (∀ l, Fin (code.dC l)))
      ((∀ l, Fin (code.dE l)) × (∀ l, Fin (code.dC l))) ℂ :=
  Matrix.of fun i j => ∏ l, code.θ l (i.1 l, i.2 l) (j.1 l, j.2 l)

/-- The joint decoding error of the message tuple `m` (Eq. (114)):
`1 − Tr[(Λ^{m_1} ⊗ ⋯ ⊗ Λ^{m_L}) (N^{⊗n} ∘ E^{(m)})(θ_{E_1C_1} ⊗ ⋯ ⊗ θ_{E_LC_L})]`, where the
product POVM element acts on receiver `l`'s registers `B_l^{⊗n} ⊗ C_l`. -/
noncomputable def BroadcastCode.error (code : BroadcastCode A B n M)
    (N : WildeQIT.QChannel A (∀ l, B l)) (m : ∀ l, Fin (M l)) : ℝ :=
  1 - (∑ i : (Fin n → ∀ l, B l) × (∀ l, Fin (code.dC l)),
        ∑ j : (Fin n → ∀ l, B l) × (∀ l, Fin (code.dC l)),
        (∏ l, code.dec l (m l) (fun k => i.1 k l, i.2 l) (fun k => j.1 k l, j.2 l)) *
          chanTensorPowApplyId N n (chanApplyId (code.enc m) code.sharedState) j i).re

end UnivCorrDetect


