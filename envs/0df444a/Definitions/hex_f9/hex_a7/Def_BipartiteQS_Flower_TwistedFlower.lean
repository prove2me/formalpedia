-- Prove2me | Definitions.hex_f9.hex_a7.Def_BipartiteQS_Flower_TwistedFlower
-- name    : BipartiteQS_Flower_TwistedFlower
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T13:11:35.96909+00:00
-- url     : https://prove2.me/theorems/f9a74bf3-83f2-59ad-8fb2-6bb756151643
-- title:
--   The twisted flower state of Proposition 4.25 with purification (2dm)^{-1/2} Σ |i⟩|jk⟩|i⟩|jk⟩ V_k U_j|i⟩
-- statement:
--   Let $U$ and $V_1,\dots,V_m$ be matrices on $\mathbb C^G$, $d=|G|$, $U_0=\mathbb 1$, $U_1=U$. The state $\rho^{AA'BB'}$ is the reduced state on $AA'BB'$ of
--   $$|\psi\rangle=\frac1{\sqrt{2dm}}\sum_{i\in G,\ j\in\{0,1\},\ k=1\dots m}|i\rangle^A|jk\rangle^{A'}|i\rangle^B|jk\rangle^{B'}V_kU_j|i\rangle^C,$$
--   a bipartite state with Alice holding $AA'$ and Bob holding $BB'$ ($A'$, $B'$ of dimension $2m$).
--
--   **Formalization Note** Registers are ordered $((A,A'),(B,B')),C$; the labels $jk$ are pairs in `Fin 2 × Fin m` ($k$ 0-based).
-- source:
--   Christandl, The Structure of Bipartite Quantum States (2006), arXiv:quant-ph/0604183v1, Proposition 4.25, p. 148

import Mathlib
import Definitions.hex_d5.hex_d4.Def_BipartiteQS_Flower_FlowerState

/-!
# Twisted flower states (Christandl 2006, Proposition 4.25, p. 148)

Christandl, *The Structure of Bipartite Quantum States* (PhD thesis, 2006),
arXiv:quant-ph/0604183v1, PDF page 175. `A`, `B`, `C` have basis `G` (`d = |G|`); `A'`, `B'`
have basis `Fin 2 × Fin m` (the labels `jk`, `j ∈ {0,1}`, `k = 1…m`, 0-based). Registers are
ordered `((A, A'), (B, B'))`, then `C`.
-/

noncomputable section

open scoped Matrix

namespace BipartiteQS.Flower

open QAlgorithms

/-- The purification of Proposition 4.25 (p. 148):
`|ψ⟩ = (2dm)^{-1/2} Σ_{i, j ∈ {0,1}, k} |i⟩_A |jk⟩_{A'} |i⟩_B |jk⟩_{B'} V_k U_j |i⟩_C`,
`U_0 = 𝟙`, `U_1 = U`. Coordinates: `((a, a'), (b, b')), c ↦
[a = b ∧ a' = b'] (V_{k} U_{j})_{c a} / √(2dm)` with `a' = (j, k)`. -/
def twistedFlowerVector {G : Type} [Fintype G] [DecidableEq G] {m : ℕ} (U : Matrix G G ℂ)
    (V : Fin m → Matrix G G ℂ) :
    EuclideanSpace ℂ (((G × (Fin 2 × Fin m)) × (G × (Fin 2 × Fin m))) × G) :=
  WithLp.toLp 2 fun x =>
    if x.1.1.1 = x.1.2.1 ∧ x.1.1.2 = x.1.2.2 then
      (V x.1.1.2.2 * unitaryJ U x.1.1.2.1) x.2 x.1.1.1 /
        ((Real.sqrt (2 * Fintype.card G * m) : ℝ) : ℂ)
    else 0

/-- The state `ρ^{AA'BB'} = Tr_C |ψ⟩⟨ψ|` of Proposition 4.25 (p. 148), Alice holding `AA'` and
Bob `BB'`. -/
def twistedFlowerState {G : Type} [Fintype G] [DecidableEq G] {m : ℕ} (U : Matrix G G ℂ)
    (V : Fin m → Matrix G G ℂ) :
    Matrix ((G × (Fin 2 × Fin m)) × (G × (Fin 2 × Fin m)))
      ((G × (Fin 2 × Fin m)) × (G × (Fin 2 × Fin m))) ℂ :=
  traceRight (pureDensity (twistedFlowerVector U V))

end BipartiteQS.Flower


