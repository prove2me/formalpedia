-- Prove2me | Definitions.hex_84.hex_2b.Def_QMarkovRobust_EntPurif
-- name    : QMarkovRobust_EntPurif
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:34:28.750945+00:00
-- url     : https://prove2.me/theorems/842b6f2d-dde4-53cc-bb38-80e69d876d3e
-- title:
--   Entanglement of purification $E_P(\rho_{AC})$ (Eq. (50))
-- statement:
--   For an operator $\rho_{AC}$, the **entanglement of purification** (p. 9, after Terhal-Horodecki-Leung-DiVincenzo) is
--   $$E_P(\rho_{AC})=\inf S(AE)_\varphi,$$
--   over all finite-dimensional $E=\mathbb C^e$, $F=\mathbb C^f$ and pure states $\varphi_{AEFC}$ with $\operatorname{Tr}_{EF}\varphi=\rho_{AC}$; $S(AE)$ is the entropy in bits of the $AE$ marginal. The helper $\mathrm{margAL}$ is the $A\otimes L$ marginal $\operatorname{Tr}_{RC}$ of an operator on $A\times(L\times R)\times C$.
--
--   **Formalization Note.** The paper writes (50) as an infimum over isometric embeddings $B\hookrightarrow EF$ of one purification $\varphi_{ABC}$. Every purification of $\rho_{AC}$ arises from a fixed one by an isometry on the purifying system (after enlarging $F$, which does not change $S(AE)$), so the two infima coincide. The value lies in the extended reals and is $+\infty$ when $\rho_{AC}$ has no purification (it is not a state).
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Section IV, p. 9, Eq. (50)

import Mathlib
import Definitions.hex_46.hex_d8.Def_QMarkovRobust_Blocks

/-!
# Entanglement of purification E_P (Eq. (50))

Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Section IV, p. 9 (after Terhal, Horodecki,
Leung, DiVincenzo [20]).
-/

noncomputable section

open scoped Matrix ComplexOrder Kronecker

namespace QMarkovRobust

variable {A C : Type} [Fintype A] [Fintype C] [DecidableEq A] [DecidableEq C]

/-- The `A ⊗ L` marginal `Tr_{R C}` of an operator on `A × (L × R) × C`. For a purification
`φ_{A E F C}` this is `φ_{A E}`. -/
def margAL {L R : Type} [Fintype L] [Fintype R] [DecidableEq L] [DecidableEq R]
    (M : Matrix (A × (L × R) × C) (A × (L × R) × C) ℂ) : Matrix (A × L) (A × L) ℂ :=
  WildeQIT.partialTraceRight (asLR M)

/-- **Entanglement of purification, Eq. (50)** (PDF p. 9):
`E_P(ρ_AC) = inf S(AE)`, the entropy (bits) of the `AE` marginal of a pure state `φ_{A E F C}`
whose `AC` marginal is `ρ_AC`, over all finite-dimensional `E = ℂ^e`, `F = ℂ^f`. (The paper
writes the infimum over isometric embeddings `B ↪ E F` of one purification `φ_{ABC}`; every
purification of `ρ_AC` is of that form, so the two infima coincide.) Valued in `EReal`
(`+∞` if `ρ_AC` has no purification, i.e. is not a state). -/
def entPurif (ρAC : Matrix (A × C) (A × C) ℂ) : EReal :=
  ⨅ (e : ℕ) (f : ℕ) (φ : A × (Fin e × Fin f) × C → ℂ)
    (_ : IsUnitVec φ ∧ margAC (pureState φ) = ρAC),
    ((vnEntropy (margAL (pureState φ)) : ℝ) : EReal)

end QMarkovRobust


