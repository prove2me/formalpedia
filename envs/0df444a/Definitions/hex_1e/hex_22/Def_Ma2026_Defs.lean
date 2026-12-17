-- Prove2me | Definitions.hex_1e.hex_22.Def_Ma2026_Defs
-- name    : Ma2026_Defs
-- status  : Definition
-- author  : @Meshaal Alenezi
-- created : 2026-12-17T01:36:52.103468+00:00
-- url     : https://prove2.me/theorems/1e22f0e6-b433-5430-98d1-07082d6fb42b
-- title:
--   Real symmetric majorants, symplectic forms, PPT covariance matrices and the cone K
-- statement:
--   toC embeds a real matrix into complex matrices. IsRealMajorant A B X says X is real symmetric with X - A and X - B positive semidefinite (Loewner order), and IsMinRealMajorant adds that no other real majorant Y lies below X. Omega k is the block-diagonal symplectic form with k blocks [[0,1],[-1,0]], indexed by Fin 2 x Fin k. For a bipartite system with mA and mB modes, OmegaAB = Omega_A (+) Omega_B and OmegaTilde = Omega_A (+) (-Omega_B) is its partial transpose, with Lambda = I (+) diag(1,-1,...). IsPPTCov V says V is real symmetric with V + i OmegaAB and V + i OmegaTilde positive semidefinite (a Gaussian covariance matrix whose partial transpose is also physical); IsMinPPT adds minimality. Phi J H = (H + J^T H J)/2 and InK H says H is symmetric with Phi_OmegaAB(H) and Phi_OmegaTilde(H) positive semidefinite (the cone K after the Cayley transform). rot, Ttheta, Omega4 and willBlock are the explicit 2x2 and 4x4 matrices used in the construction of Theorem 6 and the proof of Corollary 1.
-- source:
--   S. Ma, Minimal real symmetric majorants of Hermitian matrices with applications to Gaussian quantum states, arXiv:2612.24548 (2026), Sections 2 and 5 (definitions of U_R(A,B), Omega, Omega tilde, PPT condition, Cayley transform, cone K)

import Mathlib

/-!
# Definitions for S. Ma, "Minimal real symmetric majorants of Hermitian matrices with
applications to Gaussian quantum states", arXiv:2612.24548 (2026)

Matrices are indexed by a finite type. `A ⪰ B` in the paper is `(A - B).PosSemidef` here.
-/

set_option autoImplicit false

open Matrix
open scoped ComplexOrder

namespace Ma2026

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A real matrix viewed as a complex matrix. -/
def toC (X : Matrix n n ℝ) : Matrix n n ℂ := X.map (fun x => (x : ℂ))

/-- A real vector viewed as a complex vector. -/
def realVec (v : n → ℝ) : n → ℂ := fun i => (v i : ℂ)

/-- `X ∈ 𝒰_ℝ(A, B)`: `X` is real symmetric and `X ⪰ A`, `X ⪰ B`. -/
def IsRealMajorant (A B : Matrix n n ℂ) (X : Matrix n n ℝ) : Prop :=
  X.IsSymm ∧ (toC X - A).PosSemidef ∧ (toC X - B).PosSemidef

/-- `X ∈ Min 𝒰_ℝ(A, B)`: `X ∈ 𝒰_ℝ(A, B)` and no other element of `𝒰_ℝ(A, B)` lies below it. -/
def IsMinRealMajorant (A B : Matrix n n ℂ) (X : Matrix n n ℝ) : Prop :=
  IsRealMajorant A B X ∧ ∀ Y : Matrix n n ℝ, IsRealMajorant A B Y → (X - Y).PosSemidef → Y = X

/-- `J₀ = [[0, 1], [-1, 0]]`. -/
def J0 : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]

/-- `Ω_k = J₀ ⊕ ⋯ ⊕ J₀` (`k` blocks), indexed by `Fin 2 × Fin k` (Mathlib's `blockDiagonal` puts the block index second). -/
def Omega (k : ℕ) : Matrix (Fin 2 × Fin k) (Fin 2 × Fin k) ℝ := blockDiagonal (fun _ => J0)

/-- `Z₀ = diag(1, -1)`. -/
def Z0 : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

/-- Phase-space index set of a bipartite system with `mA` and `mB` modes. -/
abbrev Idx (mA mB : ℕ) := (Fin 2 × Fin mA) ⊕ (Fin 2 × Fin mB)

/-- `Ω = Ω_A ⊕ Ω_B`. -/
def OmegaAB (mA mB : ℕ) : Matrix (Idx mA mB) (Idx mA mB) ℝ :=
  fromBlocks (Omega mA) 0 0 (Omega mB)

/-- `Ω̃ = Ω_A ⊕ (-Ω_B)`. -/
def OmegaTilde (mA mB : ℕ) : Matrix (Idx mA mB) (Idx mA mB) ℝ :=
  fromBlocks (Omega mA) 0 0 (-Omega mB)

/-- `Λ = I ⊕ diag(1, -1) ⊕ ⋯ ⊕ diag(1, -1)`, the partial transposition on subsystem `B`. -/
def Lambda (mA mB : ℕ) : Matrix (Idx mA mB) (Idx mA mB) ℝ :=
  fromBlocks 1 0 0 (blockDiagonal (fun _ : Fin mB => Z0))

/-- A PPT covariance matrix: `V` real symmetric with `V + iΩ ⪰ 0` and `V + iΩ̃ ⪰ 0`
(equivalently `V ∈ 𝒰_ℝ(-iΩ, -iΩ̃)`). -/
def IsPPTCov (mA mB : ℕ) (V : Matrix (Idx mA mB) (Idx mA mB) ℝ) : Prop :=
  V.IsSymm ∧ (toC V + Complex.I • toC (OmegaAB mA mB)).PosSemidef ∧
    (toC V + Complex.I • toC (OmegaTilde mA mB)).PosSemidef

/-- A minimally PPT covariance matrix: a minimal element of the PPT covariance matrices. -/
def IsMinPPT (mA mB : ℕ) (V : Matrix (Idx mA mB) (Idx mA mB) ℝ) : Prop :=
  IsPPTCov mA mB V ∧
    ∀ W, IsPPTCov mA mB W → (V - W).PosSemidef → W = V

/-- `Φ_J(H) = (H + Jᵀ H J) / 2`. -/
noncomputable def Phi {k : Type*} [Fintype k] (J H : Matrix k k ℝ) : Matrix k k ℝ := (1 / 2 : ℝ) • (H + Jᵀ * H * J)

/-- The cone `𝒦` of real symmetric `H` with `Φ_Ω(H) ⪰ 0` and `Φ_Ω̃(H) ⪰ 0`. -/
def InK (mA mB : ℕ) (H : Matrix (Idx mA mB) (Idx mA mB) ℝ) : Prop :=
  H.IsSymm ∧ (Phi (OmegaAB mA mB) H).PosSemidef ∧ (Phi (OmegaTilde mA mB) H).PosSemidef

/-- `e^{θ J₀} = [[cos θ, sin θ], [-sin θ, cos θ]]`, written out. -/
noncomputable def rot (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, Real.sin θ; -Real.sin θ, Real.cos θ]

/-- `T_θ = [[0, e^{θ J₀} Z₀], [Z₀, 0]]` as a `4 × 4` matrix. -/
noncomputable def Ttheta (θ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, Real.cos θ, -Real.sin θ;
     0, 0, -Real.sin θ, -Real.cos θ;
     1, 0, 0, 0;
     0, -1, 0, 0]

/-- `Ω₂ = J₀ ⊕ J₀` as a `4 × 4` matrix. -/
def Omega4 : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; -1, 0, 0, 0; 0, 0, 0, 1; 0, 0, -1, 0]

/-- The Williamson block `[[ν, i], [-i, ν]]`. -/
noncomputable def willBlock (ν : ℝ) : Matrix (Fin 2) (Fin 2) ℂ := !![(ν : ℂ), Complex.I; -Complex.I, (ν : ℂ)]

end Ma2026


