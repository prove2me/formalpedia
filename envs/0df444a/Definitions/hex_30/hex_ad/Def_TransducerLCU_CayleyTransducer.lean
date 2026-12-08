-- Prove2me | Definitions.hex_30.hex_ad.Def_TransducerLCU_CayleyTransducer
-- name    : TransducerLCU_CayleyTransducer
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:26:00.960684+00:00
-- url     : https://prove2.me/theorems/30ad04ec-86ac-51b0-bd68-e005b1960f2d
-- title:
--   The Cayley LCU transducer $S=\Phi\,\mathcal U_p^\dagger S_V\mathcal U_p$ (Eqs. (122)-(124)) and $\mathrm{Cay}(Y)=(I-iY)(I+iY)^{-1}$
-- statement:
--   The registers are system, signal (zero state $|0\rangle_{\mathrm{sig}}$), index $j$ (zero state $|0\rangle_{\mathrm{ind}}$) and the clock registers of the Lemma 3.1 transducers. Each $V_j=U_j(P)$ is a circuit of Assumption 2.1 on signal $\otimes$ system, and $S_{V_j}=[0,E_{V_j};B_{V_j},T_{V_j}]$ is its clock transducer (Eq. (33)).
--
--   * $S_V$ is $\bigoplus_jS_{V_j}$ with all public sectors first (p. 25): $E_V=\mathrm{diag}(E_{V_j})$, $B_V=\mathrm{diag}(B_{V_j})$, $T_V=\mathrm{diag}(T_{V_j})$. The private sectors are the direct sum over $j$ of $\mathbb C^{C_j}\otimes$ (signal $\otimes$ system).
--   * $\mathcal U_p=|0\rangle\langle0|_{\mathrm{clock}}\otimes U_p\otimes I+\sum_{k\ne0}|k\rangle\langle k|\otimes I$ (Eq. (123)).
--   * $\Phi=\mathrm{diag}(\Phi_0,I)$ with $\Phi_0=i(I-2|0\rangle\langle0|_{\mathrm{ind}}\otimes|0\rangle\langle0|_{\mathrm{sig}}\otimes I)$ (Eq. (124)).
--   * $S=\Phi\,\mathcal U_p^\dagger S_V\mathcal U_p$ (Eq. (122)).
--
--   The public space of $S$ is "all ancilla registers zero": index $0$, signal $0$, clock $0$, a copy of the system. $S$ is written in block form with respect to this public space and its orthogonal complement. $\mathrm{Cay}(Y)=(I-iY)(I+iY)^{-1}$ (Eq. (125)).
--
--   **Formalization Note** Clock registers of different lengths $C_j+1$ are kept as a direct sum rather than padded to $\max_jC_j$; no block of $S$ changes.
-- source:
--   arXiv:2609.40073v1, Section 4.1, Eqs. (119)-(125), pp. 25-26

import Mathlib
import Definitions.hex_a9.hex_b1.Def_TransducerLCU_Transducer
import Definitions.hex_65.hex_74.Def_TransducerLCU_ClockTransducer
import Definitions.hex_a8.hex_a4.Def_TransducerLCU_SharedAccess

open Matrix

noncomputable section

namespace TransducerLCU

/-!
# The Cayley LCU transducer `S = Φ 𝒰_p† S_V 𝒰_p` (Section 4.1, Eqs. (119)–(125))

arXiv:2609.40073v1, Section 4.1, Eqs. (119)–(125), pp. 25–26.

Registers: system `Sys`, signal `Sig` (the block-encoding ancilla, zero state `sig0`), index `Ix`
(zero state `i0`), and the clock registers of the Lemma 3.1 transducers. Each `V_j` is a circuit of
Assumption 2.1 (`SharedCircuits (Sig × Sys) Ix r`) on `W = Sig × Sys`; `S_{V_j}` is its clock
transducer (Eq. (33)) on `W ⊕ (Fin C_j × W)`.

* `S_V` is `⊕_j S_{V_j}` with all public sectors first: it acts on
  `Ω = (Ix × W) ⊕ (SelIdx × W)`, `SelIdx = Σ_j Fin C_j`, with `S_V = [D_V, E_V; B_V, T_V]` and
  `D_V = diag(D_{V_j})`, `E_V = diag(E_{V_j})`, `B_V = diag(B_{V_j})`, `T_V = diag(T_{V_j})`
  (block-diagonal in `j`; `D_{V_j} = 0` when `C_j ≥ 1`).
* `𝒰_p = |0⟩⟨0|_clock ⊗ U_p ⊗ I_{sig,sys} + Σ_{k≠0} |k⟩⟨k| ⊗ I` (Eq. (123)): `U_p ⊗ I_W` on the clock-`0`
  sector `Ix × W`, identity on the private sector.
* `Φ = [Φ_0, 0; 0, I]`, `Φ_0 = i (I − 2 |0⟩⟨0|_ind ⊗ |0⟩⟨0|_sig ⊗ I_sys)` (Eq. (124)).
* `S = Φ 𝒰_p† S_V 𝒰_p` (Eq. (122)).
* The public space of `S` is "all ancilla registers zero": index `i0`, signal `sig0`, clock `0`; it
  is a copy of `Sys`. `cayleyEquiv` identifies `Ω` with `Sys ⊕ (Rest ⊕ (SelIdx × W))`, `Rest` the
  clock-`0` basis states with index or signal nonzero, so that `S` is read as `[D, E; B, T]` with
  respect to (public = `Sys`, private = everything else).
* `Cay(Y) = (I − iY)(I + iY)⁻¹` (Eq. (125)).
-/

variable {Sys Sig Ix : Type} [Fintype Sys] [DecidableEq Sys] [Fintype Sig] [DecidableEq Sig]
  [Fintype Ix] [DecidableEq Ix] {r : ℕ}

/-- The Cayley transform `Cay(Y) = (I − iY)(I + iY)⁻¹` (Eq. (125)). -/
def cayley {n : Type} [Fintype n] [DecidableEq n] (Y : Matrix n n ℂ) : Matrix n n ℂ :=
  (1 - Complex.I • Y) * (1 + Complex.I • Y)⁻¹

/-- `S_V = ⊕_j S_{V_j}` with the public sectors first (Section 4.1, p. 25), each `S_{V_j}` the clock
transducer (Eq. (33)) of `V_j = U_j(P)`. -/
def selectTransducer (D : SharedCircuits (Sig × Sys) Ix r)
    (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) :
    Matrix ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys)))
      ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys))) ℂ :=
  Matrix.fromBlocks
    (fun x y => if x.1 = y.1 then clockD (D.G x.1) x.2 y.2 else 0)
    (fun x y => if x.1 = y.1.1 then clockE (D.G y.1.1) (D.Q P y.1.1) x.2 (y.1.2, y.2) else 0)
    (fun x y => if x.1.1 = y.1 then clockB (D.G x.1.1) (x.1.2, x.2) y.2 else 0)
    (fun x y => if h : x.1.1 = y.1.1 then
        clockT (D.G y.1.1) (D.Q P y.1.1) (Fin.cast (congrArg D.C h) x.1.2, x.2) (y.1.2, y.2)
      else 0)

/-- `𝒰_p = |0⟩⟨0|_clock ⊗ U_p ⊗ I + Σ_{k≠0} |k⟩⟨k| ⊗ I` (Eq. (123)). -/
def bigUp (D : SharedCircuits (Sig × Sys) Ix r) (Up : Matrix Ix Ix ℂ) :
    Matrix ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys)))
      ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys))) ℂ :=
  Matrix.fromBlocks (Matrix.kroneckerMap (· * ·) Up (1 : Matrix (Sig × Sys) (Sig × Sys) ℂ)) 0 0 1

/-- `Φ = [Φ_0, 0; 0, I]`, `Φ_0 = i (I − 2 |0⟩⟨0|_ind ⊗ |0⟩⟨0|_sig ⊗ I)` (Eq. (124)). -/
def phaseOp (D : SharedCircuits (Sig × Sys) Ix r) (i0 : Ix) (sig0 : Sig) :
    Matrix ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys)))
      ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys))) ℂ :=
  Matrix.fromBlocks
    (Complex.I • (1 - (2 : ℂ) • (Matrix.of fun x y : Ix × (Sig × Sys) =>
      if x = y ∧ x.1 = i0 ∧ x.2.1 = sig0 then (1 : ℂ) else 0)))
    0 0 1

/-- The Cayley LCU transducer `S = Φ 𝒰_p† S_V 𝒰_p` (Eq. (122)). -/
def cayleyS (D : SharedCircuits (Sig × Sys) Ix r) (i0 : Ix) (sig0 : Sig) (Up : Matrix Ix Ix ℂ)
    (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) :
    Matrix ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys)))
      ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys))) ℂ :=
  phaseOp D i0 sig0 * (bigUp D Up)ᴴ * selectTransducer D P * bigUp D Up

/-- The clock-`0` basis states with index `i0` and signal `sig0` are a copy of `Sys`. -/
def pubSubEquiv (i0 : Ix) (sig0 : Sig) :
    {x : Ix × (Sig × Sys) // x.1 = i0 ∧ x.2.1 = sig0} ≃ Sys where
  toFun x := x.1.2.2
  invFun s := ⟨(i0, sig0, s), rfl, rfl⟩
  left_inv := by
    rintro ⟨⟨i, g, s⟩, hi, hg⟩
    simp only at hi hg
    subst hi
    subst hg
    rfl
  right_inv _ := rfl

/-- The remaining clock-`0` basis states (index or signal nonzero): part of the private space. -/
abbrev CayRest (i0 : Ix) (sig0 : Sig) : Type :=
  {x : Ix × (Sig × Sys) // ¬(x.1 = i0 ∧ x.2.1 = sig0)}

/-- The split of `Ω` into the public space `Sys` (all ancilla registers zero) and the private space
`CayRest ⊕ (SelIdx × W)`. -/
def cayleyEquiv (D : SharedCircuits (Sig × Sys) Ix r) (i0 : Ix) (sig0 : Sig) :
    ((Ix × (Sig × Sys)) ⊕ (D.SelIdx × (Sig × Sys))) ≃
      (Sys ⊕ (CayRest (Sys := Sys) i0 sig0 ⊕ (D.SelIdx × (Sig × Sys)))) :=
  (Equiv.sumCongr
      ((Equiv.sumCompl (fun x : Ix × (Sig × Sys) => x.1 = i0 ∧ x.2.1 = sig0)).symm.trans
        (Equiv.sumCongr (pubSubEquiv i0 sig0) (Equiv.refl _)))
      (Equiv.refl _)).trans
    (Equiv.sumAssoc _ _ _)

/-- `S` of Eq. (122) written in the (public `Sys`, private) block form. -/
def cayleySplit (D : SharedCircuits (Sig × Sys) Ix r) (i0 : Ix) (sig0 : Sig)
    (Up : Matrix Ix Ix ℂ) (P : Fin r → Matrix (Sig × Sys) (Sig × Sys) ℂ) :
    Matrix (Sys ⊕ (CayRest (Sys := Sys) i0 sig0 ⊕ (D.SelIdx × (Sig × Sys))))
      (Sys ⊕ (CayRest (Sys := Sys) i0 sig0 ⊕ (D.SelIdx × (Sig × Sys)))) ℂ :=
  Matrix.reindex (cayleyEquiv D i0 sig0) (cayleyEquiv D i0 sig0) (cayleyS D i0 sig0 Up P)

end TransducerLCU


