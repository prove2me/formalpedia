-- Prove2me | Definitions.hex_a2.hex_5c.Def_ZeroCapacityChannels_measureRoute
-- name    : ZeroCapacityChannels_measureRoute
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:59.663532+00:00
-- url     : https://prove2.me/theorems/a25c1392-5fdf-53ec-9004-15d22cc5a2d4
-- title:
--   The measure-and-route channel $M$: measure a control qubit, apply $N_H$ or $A_e$, reveal the outcome
-- statement:
--   For channels $\mathcal N:A_2\to B$ and $\mathcal A:A_2\to D$ with the same input, $M$ is the channel with input $A=A_1A_2$, where $A_1$ is a qubit (SOM p. 6). It measures $A_1$ in the basis $\{|0\rangle,|1\rangle\}$, applies $\mathcal N$ to $A_2$ on outcome $0$ and $\mathcal A$ on outcome $1$, and reveals the outcome to the receiver:
--   $$M(\rho)=\mathcal N\big(\langle0|\rho|0\rangle_{A_1}\big)\oplus\mathcal A\big(\langle1|\rho|1\rangle_{A_1}\big).$$
--   The paper takes $\mathcal N=N_H$ and $\mathcal A=A_e$.
--
--   **Formalization Note** The revealed outcome is the block of the direct-sum output $B\oplus D$, as for `flaggedMixture`. The Kraus operators are $K_i(\langle0|\otimes I)$ into the first block and $L_j(\langle1|\otimes I)$ into the second. The completeness relation is proved in the definition.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, SOM p. 6 (PDF 20)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2, SOM p. 6
(PDF 20), "Arbitrarily large gap between `Q^(1)` and `Q`": "Define `M` to be a channel with input
`A = A1A2`, where `A1` is a qubit and `A2` is the input space of `N_H` and `A_e`. The channel
measures the first qubit `A1` in the `{|0⟩, |1⟩}` basis and, depending on the outcome, applies one
of the channels `N_H` or `A_e` to `A2`. The outcome of the measurement is revealed to the
receiver."
-/

open Matrix

namespace ZeroCapacityChannels

/-- The measure-and-route channel `M` of SOM p. 6 built from two channels `N : A2 → B` and
`A : A2 → D` with the same input: on input `A1A2` (`A1` a qubit, `Fin 2`), it measures `A1` in the
computational basis and applies `N` to `A2` on outcome `0`, `A` on outcome `1`, revealing the
outcome: `M(ρ) = N(⟨0|ρ|0⟩_{A1}) ⊕ A(⟨1|ρ|1⟩_{A1})`, the outcome being the block (`inl` = `0`,
`inr` = `1`) of the direct-sum output `B ⊕ D`. Kraus operators `K_i (⟨0| ⊗ I)` into the first
block and `L_j (⟨1| ⊗ I)` into the second. -/
noncomputable def measureRoute {a b d : Type} [Fintype a] [Fintype b] [Fintype d]
    [DecidableEq a] (N : WildeQIT.QChannel a b) (A : WildeQIT.QChannel a d) :
    WildeQIT.QChannel (Fin 2 × a) (b ⊕ d) where
  ι := N.ι ⊕ A.ι
  K := fun k => match k with
    | Sum.inl i => Matrix.of fun y tx => match y with
        | Sum.inl y' => if tx.1 = 0 then N.K i y' tx.2 else 0
        | Sum.inr _ => 0
    | Sum.inr j => Matrix.of fun y tx => match y with
        | Sum.inl _ => 0
        | Sum.inr y' => if tx.1 = 1 then A.K j y' tx.2 else 0
  complete := by
    ext ⟨t, x⟩ ⟨t', x'⟩
    have hN := congrFun (congrFun N.complete x) x'
    have hA := congrFun (congrFun A.complete x) x'
    simp only [Matrix.sum_apply, Matrix.mul_apply, Matrix.conjTranspose_apply] at hN hA
    simp only [Fintype.sum_sum_type, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply, star_zero, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add]
    simp only [Complex.star_def, Matrix.one_apply] at hN hA
    fin_cases t <;> fin_cases t' <;> simp [hN, hA, Matrix.one_apply]

end ZeroCapacityChannels


