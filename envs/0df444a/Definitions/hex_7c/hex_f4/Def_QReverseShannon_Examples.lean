-- Prove2me | Definitions.hex_7c.hex_f4.Def_QReverseShannon_Examples
-- name    : QReverseShannon_Examples
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T08:38:12.067403+00:00
-- url     : https://prove2.me/theorems/7cf44831-23b1-532e-9697-47fc04442b5e
-- title:
--   The variable-entropy channel $M_d$ (via $M_{d,F}$) and the clueless Eve channel $\mathcal N_d$ (Eq. (95))
-- statement:
--   $M_{d,F}:\mathbb C^2\to\mathbb C^{d+1}_B\otimes\mathbb C^{d+1}_E$, $|0\rangle\mapsto|00\rangle$, $|1\rangle\mapsto d^{-1/2}\sum_{i=1}^d|ii\rangle$ (p. 14); its channel is $M_d:\rho\mapsto\langle0|\rho|0\rangle|0\rangle\langle0|+\langle1|\rho|1\rangle\frac1d\sum_{i=1}^d|i\rangle\langle i|$ (p. 10). $U_{\mathcal N_d}:\mathbb C^{d+1}\to\mathbb C^{d+1}_B\otimes\mathbb C^d_E$, $|0\rangle\mapsto|\Phi_d\rangle=d^{-1/2}\sum_{i=1}^d|i\rangle_B|i\rangle_E$, $|i\rangle\mapsto|0\rangle_B|i\rangle_E$ for $1\le i\le d$ (Eq. (95)).
--
--   **Formalization Note.** $E$ of $\mathcal N_d$ has basis $|1\rangle,\dots,|d\rangle$, indexed by `Fin d` shifted by one.
-- source:
--   Bennett, Devetak, Harrow, Shor, Winter, The quantum reverse Shannon theorem and resource tradeoffs for simulating quantum channels, arXiv:0912.5537v5, Sec. II-B, p. 10; Sec. II-C, p. 14; Eq. (95), p. 29

import Mathlib

/-!
# The variable-entropy channel `M_d` and the clueless Eve channel `N_d`

Bennett, Devetak, Harrow, Shor, Winter, arXiv:0912.5537v5:

* Sec. II-B, p. 10: "for any d, define the 'variable-entropy' channel `M_d` mapping 2 dimensions to
  d + 1 dimensions as follows: it measures the input, and upon outcome 0, outputs `|0⟩⟨0|`, and upon
  outcome 1, outputs `(1/d) ∑_{i=1}^d |i⟩⟨i|`." Sec. II-C, p. 14: its feedback isometry is
  `M_{d,F} = |00⟩^{BE}⟨0|^A + (1/√d) ∑_{i=1}^d |ii⟩^{BE}⟨1|^A`.
* Sec. IV-E3, Eq. (95), p. 29: "The channel `N_d` maps d+1 → d+1 dimensions. We define it in terms of
  its isometric extension as follows: `U_{N_d} = |Φ_d⟩^{BE}⟨0|^A + ∑_{i=1}^d |0⟩^B|i⟩^E⟨i|^A`, where
  `|Φ_d⟩ = (1/√d) ∑_{i=1}^d |i, i⟩`."

Channels are given by these isometric extensions (`Matrix (B × E) A ℂ`); `ℂ^{d+1}` is indexed by
`Fin (d+1)` with basis `|0⟩, …, |d⟩`.
-/

namespace QReverseShannon

/-- `M_{d,F} : ℂ² → ℂ^{d+1}_B ⊗ ℂ^{d+1}_E`, `|0⟩ ↦ |00⟩`, `|1⟩ ↦ d^{-1/2} ∑_{i=1}^d |ii⟩` (p. 14). Its
channel `Tr_E` is `M_d`: `ρ ↦ ⟨0|ρ|0⟩ |0⟩⟨0| + ⟨1|ρ|1⟩ (1/d) ∑_{i=1}^d |i⟩⟨i|`. -/
noncomputable def isoMd (d : ℕ) : Matrix (Fin (d + 1) × Fin (d + 1)) (Fin 2) ℂ :=
  Matrix.of fun be a =>
    if a = 0 then (if be.1 = 0 ∧ be.2 = 0 then 1 else 0)
    else (if be.1 = be.2 ∧ be.1 ≠ 0 then ((Real.sqrt d)⁻¹ : ℂ) else 0)

/-- `U_{N_d} : ℂ^{d+1}_A → ℂ^{d+1}_B ⊗ ℂ^d_E` (Eq. (95)), with `E`'s basis `|1⟩, …, |d⟩` indexed by
`e : Fin d` standing for `e + 1`: `|0⟩ ↦ |Φ_d⟩^{BE}`, `|i⟩ ↦ |0⟩^B|i⟩^E` for `1 ≤ i ≤ d`. -/
noncomputable def isoNd (d : ℕ) : Matrix (Fin (d + 1) × Fin d) (Fin (d + 1)) ℂ :=
  Matrix.of fun be a =>
    if (a : ℕ) = 0 then (if (be.1 : ℕ) = (be.2 : ℕ) + 1 then ((Real.sqrt d)⁻¹ : ℂ) else 0)
    else (if (be.1 : ℕ) = 0 ∧ (a : ℕ) = (be.2 : ℕ) + 1 then 1 else 0)

end QReverseShannon


