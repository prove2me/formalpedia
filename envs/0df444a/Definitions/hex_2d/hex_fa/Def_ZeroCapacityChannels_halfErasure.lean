-- Prove2me | Definitions.hex_2d.hex_fa.Def_ZeroCapacityChannels_halfErasure
-- name    : ZeroCapacityChannels_halfErasure
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T05:38:57.891281+00:00
-- url     : https://prove2.me/theorems/2dfa9f70-fc91-5b0a-a2b4-e16f3201bc12
-- title:
--   The 50% erasure channel $A_e$ on an input of any dimension
-- statement:
--   For a finite input system $C$, the **50% erasure channel** delivers the input with probability $1/2$ and otherwise outputs an erasure flag $|e\rangle$ orthogonal to $C$ (p. 6):
--   $$A_e(\rho)=\tfrac12\rho\oplus\tfrac12\operatorname{Tr}(\rho)\,|e\rangle\langle e|\qquad\text{on } C\to C\oplus\mathbb C|e\rangle .$$
--   It has Kraus operators $\tfrac1{\sqrt2}\sum_x|x\rangle\langle x|$ (delivery) and $\tfrac1{\sqrt2}|e\rangle\langle j|$ for each basis vector $j$ (erasure). Its environment therefore receives $C$ exactly when the output is erased.
--
--   **Formalization Note** The output is `Option C`, where `some x` is the copy of $|x\rangle$ and `none` is $|e\rangle$. The input dimension is the cardinality of `C`, so `halfErasure (Fin 4)` is the paper's $A_e^{(4)}$. The completeness relation is proved in the definition.
-- source:
--   Smith, Yard, Quantum Communication With Zero-Capacity Channels, arXiv:0807.4935v2, p. 6 (PDF 6); SOM pp. 2–3 (PDF 16–17)

import Mathlib
import Definitions.hex_b4.hex_b5.Def_WildeQIT_QChannel

/-!
Smith, Yard, *Quantum Communication With Zero-Capacity Channels*, arXiv:0807.4935v2, p. 6
(PDF 6): "a 50% erasure channel `A_e` with a four-level input which half of the time delivers the
input state to the output, otherwise telling the receiver that an erasure has occurred"; SOM p. 2
(PDF 16): "let `A_e` be a 50%-erasure channel with input space `C` of dimension …"; SOM p. 3
(PDF 17): "with equal probability, `N_e` either delivers `C` to its output `D` or to its
environment `F`".
-/

open Matrix

namespace ZeroCapacityChannels

/-- The 50% erasure channel `A_e` with input `C` (any finite type `c`, so any input dimension):
`A_e(ρ) = ½ ρ ⊕ ½ Tr(ρ) |e⟩⟨e|` on `C → C ⊕ ℂ|e⟩`. The output is `Option c`, with `some x` the copy
of the input basis vector `x` and `none` the erasure flag `|e⟩`. Kraus operators:
`K_none = (1/√2) ∑_x |some x⟩⟨x|` (delivery) and `K_{some j} = (1/√2) |e⟩⟨j|` (erasure, the input
goes to the environment). -/
noncomputable def halfErasure (c : Type) [Fintype c] [DecidableEq c] :
    WildeQIT.QChannel c (Option c) where
  ι := Option c
  K := fun k => match k with
    | none => Matrix.of fun y x => if y = some x then ((Real.sqrt 2)⁻¹ : ℂ) else 0
    | some j => Matrix.of fun y x => if y = none ∧ x = j then ((Real.sqrt 2)⁻¹ : ℂ) else 0
  complete := by
    have h2 : ((Real.sqrt 2 : ℂ))⁻¹ * ((Real.sqrt 2 : ℂ))⁻¹ = 1 / 2 := by
      rw [← mul_inv, ← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num)]
      norm_num
    ext x x'
    simp only [Fintype.sum_option, Matrix.sum_apply, Matrix.mul_apply,
      Matrix.conjTranspose_apply, Matrix.of_apply]
    by_cases hx : x = x'
    · subst hx
      simp [apply_ite, Finset.sum_ite_eq', h2, Complex.conj_ofReal]
      norm_num
    · simp [apply_ite, hx, Matrix.one_apply_ne hx, Finset.sum_ite_eq', Ne.symm hx]

end ZeroCapacityChannels


