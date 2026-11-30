-- Prove2me | Definitions.hex_07.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_MapStarMulVec
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_ScalarTuples_MapStarMulVec
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:23:14.058585+00:00
-- url     : https://prove2.me/theorems/078c8d53-8309-5b36-b8b3-e7a3cfca578a
-- title:
--   Map Star Mul Vec
-- statement:
--   Definitions and structural lemmas for Map Star Mul Vec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/GlobalUnitaryForms/ScalarTuples/MapStarMulVec.lean

import Definitions.hex_fd.hex_a0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_GlobalUnitaryForms_HodgeTateFromSandwich
import Definitions.hex_c1.hex_75.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_TraceFormulaEigenvalues_FormsFin
import Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace UpperTheory.V.Z.Sym.Glob
open QuadraticAlgebra Matrix Loc
section Vec
variable {R : Type} [CommRing R] [StarRing R]
end Vec
section Shape
variable {K : Type} [Field K] {Δ τ : K}
end Shape
section Main
variable {K : Type} [Field K] {Δ τ : K}
def scaleMap (r : K) (y : EL Δ τ) : Sp Δ τ →ₗ[Lsq K Δ] Sp Δ τ where
  toFun x := (algebraMap K _ r * x.1, y * x.2)
  map_add' a b := by simp [mul_add]
  map_smul' a b := Prod.ext (by simp; ring) (mul_smul_comm _ _ _)
end Main
end UpperTheory.V.Z.Sym.Glob


