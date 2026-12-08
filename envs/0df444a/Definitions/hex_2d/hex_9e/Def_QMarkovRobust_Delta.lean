-- Prove2me | Definitions.hex_2d.hex_9e.Def_QMarkovRobust_Delta
-- name    : QMarkovRobust_Delta
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T06:33:20.670503+00:00
-- url     : https://prove2.me/theorems/2d9e3176-ecd0-5ecf-b2c5-0bf1b4564988
-- title:
--   Quantum Markov states (channel definition) and the distance $\Delta(\rho)$ of Eq. (25)
-- statement:
--   **Quantum Markov state** (pp. 4-5). A state $\mu_{ABC}$ is Markov if there is a quantum channel (completely positive, trace preserving map) $T:\mathcal B(B)\to\mathcal B(B)\otimes\mathcal B(C)$ with $\mu_{ABC}=(\mathrm{id}_A\otimes T)\mu_{AB}$, where $\mu_{AB}=\operatorname{Tr}_C\mu_{ABC}$.
--
--   **$\Delta(\rho)$, Eq. (25)** (p. 5). For a state $\rho_{ABC}$,
--   $$\Delta(\rho)=\inf\{D(\rho\|\mu):\mu\text{ Markov on }\hat A\hat B\hat C\},$$
--   over all finite-dimensional extensions $A\subseteq\hat A$, $B\subseteq\hat B$, $C\subseteq\hat C$ (isometric embeddings, of unbounded dimension), with $\rho$ carried to $\hat A\hat B\hat C$ by the embeddings. The relative entropy is in bits and $+\infty$ off support.
--
--   **Formalization Note.** The extensions are $\mathbb C^a,\mathbb C^b,\mathbb C^c$ for all $a,b,c\in\mathbb N$ with isometries $V_A,V_B,V_C$; every finite-dimensional extension is of this form up to a unitary, and $D$ is unitarily invariant. The infimum is taken in the extended reals. The channel predicates are the published `MatrixMap.IsCompletelyPositive` and `MatrixMap.IsTracePreserving`; $\mathrm{id}_A\otimes T$ is `MatrixMap.kron (MatrixMap.id A ℂ) T`.
-- source:
--   B. Ibinson, N. Linden, A. Winter, Robustness of quantum Markov chains, arXiv:quant-ph/0611057v1, Section III, pp. 4-5, Eq. (25)

import Mathlib
import Definitions.hex_8d.hex_b6.Def_QMarkovRobust_Basic
import Definitions.hex_65.hex_3c.Def_QuantumInfo_Channels_Unbundled

/-!
# Quantum Markov states and the distance Δ (Eq. (25))

Ibinson, Linden, Winter, arXiv:quant-ph/0611057v1, Section III, pp. 4-5.
-/

noncomputable section

open scoped Matrix ComplexOrder Kronecker

namespace QMarkovRobust

/-- **Quantum Markov state** (PDF pp. 4-5, after Accardi-Frigerio): a state `µ_ABC` is Markov if
there is a quantum channel (completely positive, trace preserving map)
`T : B(B) → B(B) ⊗ B(C)` with `µ_ABC = (id_A ⊗ T) µ_AB`, `µ_AB = Tr_C µ_ABC`.
`id_A ⊗ T` is the published `MatrixMap.kron (MatrixMap.id A ℂ) T`, a map from operators on
`A × B` to operators on `A × (B × C)`. -/
def IsMarkov {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (μ : Matrix (A × B × C) (A × B × C) ℂ) : Prop :=
  QAlgorithms.IsDensityMatrix μ ∧
    ∃ T : MatrixMap B (B × C) ℂ, T.IsCompletelyPositive ∧ T.IsTracePreserving ∧
      μ = (MatrixMap.kron (MatrixMap.id A ℂ) T) (margAB μ)

/-- **Δ(ρ), Eq. (25)** (PDF p. 5): `Δ(ρ) = inf { D(ρ‖µ) : µ Markov }`, where `µ` ranges over the
Markov states of every finite-dimensional extension `Â B̂ Ĉ` of `ABC` and `ρ` is carried to
`Â B̂ Ĉ` by isometric embeddings `A ↪ Â`, `B ↪ B̂`, `C ↪ Ĉ`. The extensions are `ℂ^a, ℂ^b, ℂ^c`
for all `a b c : ℕ` (every finite-dimensional space is one of these up to unitary equivalence).
The relative entropy is in bits and `+∞` off support, and the infimum is taken in `EReal`. -/
def Delta {A B C : Type} [Fintype A] [Fintype B] [Fintype C]
    [DecidableEq A] [DecidableEq B] [DecidableEq C]
    (ρ : Matrix (A × B × C) (A × B × C) ℂ) : EReal :=
  ⨅ (a : ℕ) (b : ℕ) (c : ℕ) (VA : Matrix (Fin a) A ℂ) (VB : Matrix (Fin b) B ℂ)
    (VC : Matrix (Fin c) C ℂ) (_ : IsIsometry VA ∧ IsIsometry VB ∧ IsIsometry VC)
    (μ : Matrix (Fin a × Fin b × Fin c) (Fin a × Fin b × Fin c) ℂ) (_ : IsMarkov μ),
    relEnt (embed VA VB VC ρ) μ

end QMarkovRobust


