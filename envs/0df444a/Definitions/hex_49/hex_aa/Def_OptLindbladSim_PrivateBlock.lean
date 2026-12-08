-- Prove2me | Definitions.hex_49.hex_aa.Def_OptLindbladSim_PrivateBlock
-- name    : OptLindbladSim_PrivateBlock
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-08T10:52:58.500071+00:00
-- url     : https://prove2.me/theorems/49aa71f8-013b-5582-9863-53b6036986b6
-- title:
--   Appendix A objects: S_11, S_11(0), Δ, Δ_0, Δ_1 (147), blocks Π_kXΠ_j, d and θ (148), ordered products of S_11(0), Δ_1, Δ_0
-- statement:
--   $S_{11}$ is the private-to-private block of $S$ (65); $S_{11}(0)$ is the same block with $\kappa=\beta=0$ in every $G_j$ and $\Omega$ unchanged; $\Delta=S_{11}-S_{11}(0)$. For $k>j$, $(\Delta_0)_{kj}=(|0\rangle\langle0|_{E_j}\otimes I)\Pi_k\Delta\Pi_j$ and $(\Delta_1)_{kj}=((I-|0\rangle\langle0|_{E_j})\otimes I)\Pi_k\Delta\Pi_j$; $(\Delta_0)_{jj}=\Pi_j\Delta\Pi_j$, $(\Delta_1)_{jj}=0$; both vanish for $k<j$; $\Delta_s=\sum_{j,k}(\Delta_s)_{kj}$ (147). `blkKJ X k j` is $\Pi_kX\Pi_j$. $d=(1-\mu)/(1+\mu)$ and $\theta=1-d^2$ (148). `wordProd w` is the ordered product $X_L\cdots X_1$ for a word $w$ with letters $0\mapsto S_{11}(0)$, $1\mapsto\Delta_1$, $2\mapsto\Delta_0$ ($X_1$, the letter at position $0$, acts first).
-- source:
--   Chen, Gao, Wang, Zhou, Query-Optimal and Gate-Efficient Lindbladian Simulation, arXiv:2609.18757v2, Appendix A, (147)-(148), p. 48; Proposition A.2, p. 55

import Definitions.hex_0d.hex_bb.Def_OptLindbladSim_GlobalTransducer

/-!
Chen, Gao, Wang, Zhou, arXiv:2609.18757v2, Appendix A, (147)-(148), p. 48, and Proposition A.2,
p. 55: `S_11(0)`, `Δ = S_11 − S_11(0)`, the no-jump and jump parts `Δ_0`, `Δ_1`, the blocks
`(X)_kj = Π_k X Π_j`, `d = (1−μ)/(1+μ)`, `θ = 1 − d²`, and ordered products of
`S_11(0)`, `Δ_1`, `Δ_0`.

**Formalization Note** `S_11(0)` is the private-to-private block of `S` with `κ = β = 0` in every
`G_j` and the same `Ω`. For `k > j`, `(Δ_0)_kj` keeps the entries of `Π_k Δ Π_j` whose output label
in `E_j` is `0`, `(Δ_1)_kj` those whose output label in `E_j` is nonzero; `(Δ_0)_jj = Π_j Δ Π_j`,
`(Δ_1)_jj = 0`, and both vanish for `k < j` (147). A word `X_L ⋯ X_1` is a list of letters in
`Fin 3` (`0 ↦ S_11(0)`, `1 ↦ Δ_1`, `2 ↦ Δ_0`), the letter at position `0` being `X_1`, applied first.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 4096
noncomputable section
open scoped Matrix ComplexConjugate

namespace OptLindbladSim

open LindbladQueryOptimal.Simulation

variable {AH AB ι : Type} [Fintype AH] [Fintype AB] [Fintype ι]
  [DecidableEq AH] [DecidableEq AB] [DecidableEq ι] {m : ℕ}

/-- `S_11`, the private-to-private block of the transducer `S` of (65). -/
def S11 (J : ℕ) (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) :
    Op (KIdx J m AH AB ι) :=
  blk11 (Strans J oH oB δ αH αB UH UB)

/-- `S_11(0)`: `κ = β = 0` in every `G_j`, `Ω` unchanged (p. 48). -/
def S11zero (J : ℕ) (oH : AH) (oB : AB) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) :
    Op (KIdx J m AH AB ι) :=
  blk11 (Sgen (J := J) (Gmat oH oB 0 0) (fun _ => omega UH UB))

/-- `Δ = S_11 − S_11(0)`. -/
def Delta (J : ℕ) (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι)) (UB : Op (AB × Lab m × ι)) :
    Op (KIdx J m AH AB ι) :=
  S11 J oH oB δ αH αB UH UB - S11zero J oH oB UH UB

/-- `Δ_0 = Σ_{j,k} (Δ_0)_kj` (147). -/
def Delta0 (J : ℕ) (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι))
    (UB : Op (AB × Lab m × ι)) : Op (KIdx J m AH AB ι) :=
  fun o i =>
    if (i.1 < o.1 ∧ o.2.1.1 i.1 = 0) ∨ o.1 = i.1 then Delta J oH oB δ αH αB UH UB o i else 0

/-- `Δ_1 = Σ_{j,k} (Δ_1)_kj` (147). -/
def Delta1 (J : ℕ) (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι))
    (UB : Op (AB × Lab m × ι)) : Op (KIdx J m AH AB ι) :=
  fun o i => if i.1 < o.1 ∧ o.2.1.1 i.1 ≠ 0 then Delta J oH oB δ αH αB UH UB o i else 0

/-- The block `Π_k X Π_j : K_j → K_k`, as an operator on `K`. -/
def blkKJ {J : ℕ} (X : Op (KIdx J m AH AB ι)) (k j : Fin J) : Op (KIdx J m AH AB ι) :=
  fun o i => if o.1 = k ∧ i.1 = j then X o i else 0

/-- `d = (1 − μ)/(1 + μ)` (148). -/
def dP (μ : ℝ) : ℝ := (1 - μ) / (1 + μ)

/-- `θ = 1 − d² = 4μ/(1+μ)²` (148). -/
def thetaP (μ : ℝ) : ℝ := 1 - dP μ ^ 2

/-- The letter `X ∈ {S_11(0), Δ_1, Δ_0}` coded by `0, 1, 2`. -/
def letterOp (J : ℕ) (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι))
    (UB : Op (AB × Lab m × ι)) (c : Fin 3) : Op (KIdx J m AH AB ι) :=
  if c = 0 then S11zero J oH oB UH UB
  else if c = 1 then Delta1 J oH oB δ αH αB UH UB
  else Delta0 J oH oB δ αH αB UH UB

/-- The ordered product `X_L ⋯ X_1` of a word `X_1, …, X_L` (Proposition A.2). -/
def wordProd (J : ℕ) (oH : AH) (oB : AB) (δ αH αB : ℝ) (UH : Op (AH × ι))
    (UB : Op (AB × Lab m × ι)) {len : ℕ} (w : Fin len → Fin 3) : Op (KIdx J m AH AB ι) :=
  (List.ofFn fun i => letterOp J oH oB δ αH αB UH UB (w i)).reverse.prod

end OptLindbladSim


