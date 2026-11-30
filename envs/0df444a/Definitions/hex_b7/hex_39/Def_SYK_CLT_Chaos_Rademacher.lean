-- Prove2me | Definitions.hex_b7.hex_39.Def_SYK_CLT_Chaos_Rademacher
-- name    : SYK_CLT_Chaos_Rademacher
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-30T11:08:46.867901+00:00
-- url     : https://prove2.me/theorems/b7396989-ae08-5ac7-acad-f553802e063a
-- title:
--   Rademacher
-- statement:
--   Definitions and structural lemmas for Rademacher, from Yoshinori Kamijima, Shuta Nakajima, Ryoichiro Noda, Kôhei Sasaya (TokyoProbabilityGroup/SYK_CLT; see pinned Apache-2.0 LICENSE and README.md)'s pinned Central limit theorem for the high-temperature SYK model development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/TokyoProbabilityGroup/SYK_CLT/blob/89f791ed4546496f0ad606d9b68807024f7c2924/SYK/CLT/Chaos/Rademacher.lean

module
public import Definitions.hex_02.hex_05.Def_SYK_Probability_GaussianChaos_Orthogonality
public import Definitions.hex_bc.hex_74.Def_SYK_CLT_Chaos_CliffordSignParity
public import Mathlib.Algebra.Order.Field.GeomSum
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
set_option autoImplicit true
@[expose] public section
public section
@[expose] section
open Finset Real
open SYK.GaussianChaos
namespace SYK.CLT.Rademacher
noncomputable def rad (b : Bool) : ℝ := if b then 1 else -1
@[expose] noncomputable def radE (N : ℕ) (f : (Fin N → Bool) → ℝ) : ℝ :=
  ((2 : ℝ) ^ N)⁻¹ * ∑ ε : Fin N → Bool, f ε
noncomputable def chaos (N q : ℕ) (ε : Fin N → Bool) : ℝ :=
  ∑ I ∈ (univ : Finset (Fin N)).powersetCard q, ∏ x ∈ I, rad (ε x)
noncomputable def sgnSum (N : ℕ) (ε : Fin N → Bool) : ℝ := ∑ x, rad (ε x)
end SYK.CLT.Rademacher


