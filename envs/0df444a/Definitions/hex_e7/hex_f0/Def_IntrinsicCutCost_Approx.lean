-- Prove2me | Definitions.hex_e7.hex_f0.Def_IntrinsicCutCost_Approx
-- name    : IntrinsicCutCost_Approx
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-07T09:17:20.296517+00:00
-- url     : https://prove2.me/theorems/e7f0c6b8-c2d0-5f59-a686-574f42bafb2a
-- title:
--   Reference input $\Phi$, actual and ideal outputs, and trajectory probabilities
-- statement:
--   The approximate setting of Section 3.5 uses the normalized reference input
--
--   $$
--   |\Phi\rangle=2^{-n/2}\sum_z|z\rangle_Q|z\rangle_{Q'},\qquad\Phi=|\Phi\rangle\langle\Phi|\qquad(\text{eq. }(3.13)),
--   $$
--
--   and includes the syndrome register in the output. For a circuit $C$ with trajectory operators $K_\beta$ and reported syndromes $m(\beta)$, the actual output is $\rho=(\mathcal E\otimes\mathrm{id})(\Phi)=\sum_s|s\rangle\langle s|\otimes2^{-n}\sum_{\beta:m(\beta)=s}|K_\beta\rangle\!\rangle\langle\!\langle K_\beta|$ and the ideal output is $\sigma=(\mathcal M_S\otimes\mathrm{id})(\Phi)=\sum_s|s\rangle\langle s|\otimes2^{-n}|\Pi_s\rangle\!\rangle\langle\!\langle\Pi_s|$, where $\mathcal M_S(\rho)=\sum_s|s\rangle\langle s|\otimes\Pi_s\rho\Pi_s$. The probability of a complete trajectory on the reference input is $q_\beta=2^{-n}\||K_\beta\rangle\!\rangle\|^2$.
--
--   These quantities define the fidelity $F=F(\rho,\sigma)$ and the probability $\Pr_\Phi$ of Corollary 3.9.
-- source:
--   Chia-Tung Chu, The Intrinsic Cost of Quantum Syndrome Extraction, arXiv:2609.39705v2, Section 3.5, eqs. (3.13)-(3.14), p. 19; Appendix A.4, eqs. (A.26)-(A.28), p. 39

import Mathlib
import Definitions.hex_22.hex_3f.Def_IntrinsicCutCost_Quantum
import Definitions.hex_8b.hex_e0.Def_IntrinsicCutCost_Stabilizer
import Definitions.hex_60.hex_71.Def_IntrinsicCutCost_Circuit

/-!
The approximate setting of Section 3.5 (Chu, arXiv:2609.39705v2, eqs. (3.13)-(3.14), p. 19).

The reference input is `|Φ⟩ = 2^{−n/2} ∑_z |z⟩_Q |z⟩_{Q′}`.  For a hardware circuit `c` whose
leaves report a syndrome, the output on the reference input, including the syndrome register, is
`ρ = (E ⊗ id)(Φ) = ∑_s |s⟩⟨s| ⊗ 2^{−n} ∑_{β : m(β) = s} |K_β⟩⟩⟨⟨K_β|`, and the ideal output is
`σ = (M_S ⊗ id)(Φ) = ∑_s |s⟩⟨s| ⊗ 2^{−n} |Π_s⟩⟩⟨⟨Π_s|`.  The probability of a complete trajectory
on the reference input is `q_β = 2^{−n} ‖|K_β⟩⟩‖²`.
-/

noncomputable section

namespace IntrinsicCutCost

open Matrix

variable {V D : Type} [Fintype V] [DecidableEq V] [Fintype D] [DecidableEq D]
variable {G : SimpleGraph V} {pos : D ↪ V}

/-- The actual output `ρ = (E ⊗ id)(Φ)` on syndrome ⊗ data ⊗ reference. -/
def approxOut (C : PauliList D) (c : HwCircuit G pos (Fin C.r → ZMod 2)) :
    Matrix ((Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2)))
      ((Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2))) ℂ :=
  fun x y => if x.1 = y.1 then
    ((2 : ℂ) ^ Fintype.card D)⁻¹ *
      ∑ β ∈ Finset.univ.filter (fun β => c.report β = x.1),
        vecOp (c.K β) x.2 * star (vecOp (c.K β) y.2)
  else 0

/-- The ideal output `σ = (M_S ⊗ id)(Φ)`. -/
def idealOut (C : PauliList D) :
    Matrix ((Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2)))
      ((Fin C.r → ZMod 2) × ((D → Fin 2) × (D → Fin 2))) ℂ :=
  fun x y => if x.1 = y.1 then
    ((2 : ℂ) ^ Fintype.card D)⁻¹ * (vecOp (C.proj x.1) x.2 * star (vecOp (C.proj x.1) y.2))
  else 0

/-- Probability `q_β` of a complete trajectory on the reference input. -/
def trajProb {R : Type} (c : HwCircuit G pos R) (β : c.FTraj) : ℝ :=
  (∑ p, ‖vecOp (c.K β) p‖ ^ 2) / 2 ^ Fintype.card D

end IntrinsicCutCost

end


