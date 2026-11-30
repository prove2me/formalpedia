-- Prove2me | Definitions.hex_19.hex_35.Def_Nikodym_Construction_Tangent
-- name    : Nikodym_Construction_Tangent
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T13:03:27.291807+00:00
-- url     : https://prove2.me/theorems/19358591-76a3-5eb2-b581-5a0f365e49d3
-- title:
--   Tangent
-- statement:
--   Definitions and structural lemmas for Tangent, from Ting-Wei Chao, Zach Hunter, Cosmin Pohoata, Hung-Hsun Hans Yu, Shengtong Zhang (ShengtongZhang-alt/Nikodym; see pinned Apache-2.0 LICENSE)'s pinned The sharp finite-field Nikodym exponent development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/ShengtongZhang-alt/Nikodym/blob/0cd3550000630f4653fac67db43c2d264a0ca426/Nikodym/Construction/Tangent.lean

import Definitions.hex_b1.hex_72.Def_Nikodym_Construction_Fibers
import Definitions.hex_06.hex_dd.Def_Nikodym_Construction_ProductCriterion
set_option autoImplicit true
namespace Nikodym
namespace Scaffold
section Defs
variable {R F : Type*} [CommRing R] [Field F]
noncomputable def pt (φ : R →+* F) (n q k : ℕ) (a w : Fin k → R) : Fin (k + 1) → F :=
  Fin.snoc (fun i ↦ φ (a i)) (φ (base n q k w))
noncomputable def dir (φ : R →+* F) {k : ℕ} (w : Fin k → R) : Fin (k + 1) → F :=
  Fin.snoc (fun i ↦ φ (w i)) 1
variable (φ : R →+* F) {n q k : ℕ}
variable [DecidableEq F]
noncomputable def ptFamily (n q k : ℕ) (A : Finset R) (B : Finset (Fin k → R)) :
    Fin (k + 1) → Finset F :=
  Fin.snoc (fun _ ↦ A.image φ) (B.image (φ ∘ base n q k))
noncomputable def ptSet (n q k : ℕ) (A : Finset R) (B : Finset (Fin k → R)) :
    Finset (Fin (k + 1) → F) :=
  Fintype.piFinset (ptFamily φ n q k A B)
end Defs
section SmallKernel
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q : ℕ}
end SmallKernel
section Constants
variable {n k : ℕ} {ρ : ℝ}
end Constants
section Injectivity
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
end Injectivity
section Lifting
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
end Lifting
section PrefixBelow
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
noncomputable def prefixSumBelow (n q k : ℕ) (w : Fin k → R) (i : Fin k) : R :=
  ∑ j ∈ Finset.Iio i, (D (radix n q k) j : R) * w j
variable {n q k : ℕ} {ρ : ℝ}
end PrefixBelow
section Collision
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ}
end Collision
section Main
variable {R ι κ F : Type*} [CommRing R] [Fintype ι] [Fintype κ] [Field F] [Fintype F]
variable {b : Module.Basis κ ℤ R} {σ : ι → R →+* ℝ} {φ : R →+* F} {K₀ K₁ : ℝ}
variable {n q k : ℕ} {ρ γ : ℝ} [DecidableEq F]
end Main
end Scaffold
end Nikodym


