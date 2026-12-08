-- Prove2me | Definitions.hex_3a.hex_1f.Def_QCMIRecon_regRelEnt
-- name    : QCMIRecon_regRelEnt
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:25:02.53649+00:00
-- url     : https://prove2.me/theorems/3a1f5f15-d803-5eed-afb6-ca27af0fe03a
-- title:
--   The regularized reconstruction relative entropy $a_n=\frac1n\min_{\Lambda_n}S(\rho^{\otimes n}_{BCR}\|\Lambda_n\otimes\mathrm{id}_{R^n}(\rho^{\otimes n}_{BR}))$ (Eq. (6b))
-- statement:
--   For a state $\rho_{BCR}$ and $n\ge1$,
--
--   $$
--   a_n=\frac1n\min_{\Lambda_n:B^n\to B^nC^n}S\big(\rho^{\otimes n}_{BCR}\,\big\|\,\Lambda_n\otimes\mathrm{id}_{R^n}(\rho^{\otimes n}_{BR})\big),
--   $$
--
--   the minimum over **all** quantum channels $\Lambda_n$ (not only product or permutation-invariant ones), with $\rho^{\otimes n}_{BCR}$ regrouped from $(BCR)^{\otimes n}$ to $B^nC^nR^n$. Eq. (6b) is $\lim_{n\to\infty}a_n$.
--
--   **Formalization Note** Channels are the published `WildeQIT.EntBreaking.IsQuantumChannel`; $S$ is the published `WildeQIT.QMemory.qRelEntropy`. The minimum is an infimum in `EReal` (`regRelEnt`), and `regRate ρ n` $=(1/n)\cdot$`regRelEnt ρ n`; its value at $n=0$ plays no role in a limit.
-- source:
--   Brandão, Harrow, Oppenheim, Strelchuk, Quantum Conditional Mutual Information, Reconstructed States, and State Redistribution, arXiv:1411.4921v4, Eq. (6b), p. 2

import Mathlib
import Definitions.hex_f5.hex_95.Def_WildeQIT_EntBreaking_IsQuantumChannel
import Definitions.hex_8f.hex_3c.Def_WildeQIT_QMemory_qRelEntropy
import Definitions.hex_65.hex_ee.Def_QCMIRecon_Systems
import Definitions.hex_5c.hex_ba.Def_QCMIRecon_TensorPower

open Matrix

namespace QCMIRecon

/-!
# The regularized reconstruction relative entropy (Eq. (6b))

arXiv:1411.4921v4, Theorem 1, Eq. (6b), p. 2:

  `lim_{n→∞} min_{Λ_n : B^n → B^nC^n} (1/n) S(ρ^{⊗n}_{BCR} ‖ Λ_n ⊗ id_{R^n}(ρ^{⊗n}_{BR}))`.

* `nCopy ρ n` is `ρ^{⊗n}_{BCR}` regrouped from `(BCR)^{⊗n}` to `B^n C^n R^n`, and `nCopyBR ρ n` is
  `ρ^{⊗n}_{BR}` regrouped to `B^n R^n`.
* `Λ_n` ranges over **all** quantum channels `B^n → B^n C^n`: linear maps that are completely
  positive and trace preserving, the published `WildeQIT.EntBreaking.IsQuantumChannel`.
* `S` is the published `WildeQIT.QMemory.qRelEntropy` (base 2, `EReal`, `+∞` off support).
* `regRelEnt ρ n` is the `min` over channels, written as an infimum in `EReal`, and
  `regRate ρ n = (1/n) · regRelEnt ρ n` is the `n`-th term of the sequence whose limit is (6b)
  (the term `n = 0` is irrelevant for the limit).
-/

/-- `ρ^{⊗n}_{BCR}` regrouped as an operator on `B^n C^n R^n`. -/
def nCopy {B C R : Type} (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ) (n : ℕ) :
    Matrix (((Fin n → B) × (Fin n → C)) × (Fin n → R))
      (((Fin n → B) × (Fin n → C)) × (Fin n → R)) ℂ :=
  (ShadowTomography.UpperBound.tensorPow ρ n).reindex (regroup3 n B C R) (regroup3 n B C R)

/-- `ρ^{⊗n}_{BR}` (with `ρ_BR = tr_C ρ_BCR`) regrouped as an operator on `B^n R^n`. -/
def nCopyBR {B C R : Type} [Fintype C] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ) (n : ℕ) :
    Matrix ((Fin n → B) × (Fin n → R)) ((Fin n → B) × (Fin n → R)) ℂ :=
  (ShadowTomography.UpperBound.tensorPow (margBR ρ) n).reindex (regroup2 n B R) (regroup2 n B R)

/-- `min_{Λ_n : B^n → B^nC^n} S(ρ^{⊗n}_{BCR} ‖ (Λ_n ⊗ id_{R^n})(ρ^{⊗n}_{BR}))`, the infimum over all
quantum channels `Λ_n`, in `EReal`. -/
noncomputable def regRelEnt {B C R : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ) (n : ℕ) : EReal :=
  ⨅ Λ : {Λ : Matrix (Fin n → B) (Fin n → B) ℂ →ₗ[ℂ]
      Matrix ((Fin n → B) × (Fin n → C)) ((Fin n → B) × (Fin n → C)) ℂ //
        WildeQIT.EntBreaking.IsQuantumChannel Λ},
    WildeQIT.QMemory.qRelEntropy (nCopy ρ n) (chanTensorId (⇑Λ.1) (nCopyBR ρ n))

/-- The `n`-th term `(1/n) min_{Λ_n} S(ρ^{⊗n}_{BCR} ‖ (Λ_n ⊗ id_{R^n})(ρ^{⊗n}_{BR}))` of (6b). -/
noncomputable def regRate {B C R : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C]
    [Fintype R] [DecidableEq R] (ρ : Matrix ((B × C) × R) ((B × C) × R) ℂ) (n : ℕ) : EReal :=
  (((n : ℝ)⁻¹ : ℝ) : EReal) * regRelEnt ρ n

end QCMIRecon


