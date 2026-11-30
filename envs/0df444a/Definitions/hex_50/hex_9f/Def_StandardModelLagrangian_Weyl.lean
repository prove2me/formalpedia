-- Prove2me | Definitions.hex_50.hex_9f.Def_StandardModelLagrangian_Weyl
-- name    : StandardModelLagrangian_Weyl
-- status  : Definition
-- author  : @LG
-- created : 2026-11-28T10:14:53.53125+00:00
-- url     : https://prove2.me/theorems/509f5bd5-3b77-4730-8886-5aaae5b77fe4
-- title:
--   Weyl/Pauli matrices, Minkowski metric and index raising
-- statement:
--   The Weyl/Pauli layer of the Standard Model development. For $\mu \in \{0,1,2,3\}$, `sigmaMu μ` is the $2\times 2$ complex matrix $\sigma^\mu = (\mathbb{1}, \sigma^1, \sigma^2, \sigma^3)$, where $\sigma^1, \sigma^2, \sigma^3$ are the Pauli matrices, and `sigmaTildeMu μ` is $\tilde\sigma^\mu = (\mathbb{1}, -\sigma^1, -\sigma^2, -\sigma^3)$. `eta` is the Minkowski metric $\eta = \mathrm{diag}(1,-1,-1,-1)$ as a $4\times 4$ complex matrix and `delta4` the Kronecker delta $\delta^{\mu\nu}$. The index raisers lift spacetime indices with $\eta$: `raiseIdx` raises one index of a vector-valued function $v_\mu \mapsto v^\mu$, `raiseIdx2` raises two indices of a scalar two-point function $t_{\mu\nu} \mapsto t^{\mu\nu}$, and `raiseMat2` raises two spacetime indices of a matrix of two-point functions.
-- source:
--   J. Shifflett, *Standard Model Lagrangian (including neutrino mass terms)*, http://einstein-schrodinger.com/Standard_Model.pdf (archived: https://perma.cc/QDL7-VQZZ); extract from W. N. Cottingham, D. A. Greenwood, *An Introduction to the Standard Model of Particle Physics*, 2nd ed., Cambridge University Press, 2007, with PDG 2014/2015 constants. eqs. (9) and the index conventions of eqs. (1), (6), (11);

import Mathlib

/-!
# Standard Model Lagrangian — Weyl/Pauli matrices and Minkowski data

Conventions of the source (Shifflett, *Standard Model Lagrangian (including
neutrino mass terms)*, extract from Cottingham--Greenwood 2007, PDG 2015
update): the spacetime index `μ : Fin 4` runs in the order
`σ^μ = (σ^0, σ^1, σ^2, σ^3)` of eq. (9), and the Minkowski metric has
signature `(+, -, -, -)`.
-/

namespace StandardModelLagrangian

open scoped Matrix

/-- The Weyl/Pauli matrices `σ^μ = (I, σ_x, σ_y, σ_z)` of eq. (9), as a
`Fin 4`-family of `2×2` complex matrices. -/
def sigmaMu (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  match μ with
  | 0 => 1
  | 1 => !![0, 1; 1, 0]
  | 2 => !![0, -Complex.I; Complex.I, 0]
  | 3 => !![1, 0; 0, -1]

/-- `σ̃^μ = (σ^0, -σ^1, -σ^2, -σ^3)` of eq. (9). -/
def sigmaTildeMu (μ : Fin 4) : Matrix (Fin 2) (Fin 2) ℂ :=
  if μ = 0 then 1 else -sigmaMu μ

/-- The Minkowski metric `g^{μν} = diag(1, -1, -1, -1)` in the `σ^μ` index
convention, used to raise spacetime indices throughout. -/
def eta (μ ν : Fin 4) : ℂ :=
  if μ = ν then (if μ = 0 then 1 else -1 : ℂ) else 0

/-- The Kronecker delta `δ^{μν}` of eq. (9). -/
def delta4 (μ ν : Fin 4) : ℂ := if μ = ν then 1 else 0

/-- Raising one spacetime index with the Minkowski metric:
`v^μ = g^{μν} v_ν`. -/
def raiseIdx (v : Fin 4 → ℂ) (μ : Fin 4) : ℂ := ∑ ν, eta μ ν * v ν

/-- Raising both spacetime indices of a two-index object:
`t^{μν} = g^{μα} g^{νβ} t_{αβ}`. -/
def raiseIdx2 (t : Fin 4 → Fin 4 → ℂ) (μ ν : Fin 4) : ℂ :=
  ∑ α, ∑ β, eta μ α * eta ν β * t α β

/-- Raising both spacetime indices of a matrix-valued two-index object, for
any matrix size. -/
def raiseMat2 {n : Type*} [DecidableEq n] [Fintype n]
    (t : Fin 4 → Fin 4 → Matrix n n ℂ) (μ ν : Fin 4) : Matrix n n ℂ :=
  ∑ α, ∑ β, (eta μ α * eta ν β) • t α β

end StandardModelLagrangian


