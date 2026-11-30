-- Prove2me | Definitions.hex_90.hex_73.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IsFixMapIff
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T18:21:30.780975+00:00
-- url     : https://prove2.me/theorems/9073f8a7-793c-5dcf-9a4e-237ec37e2a9e
-- title:
--   Is Fix Map Iff
-- statement:
--   Definitions and structural lemmas for Is Fix Map Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/LocalHermitianForms/IsFixMapIff.lean

import Definitions.hex_ad.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_LocalOrbitCounts_WTrans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
namespace UpperTheory.V.Z.Sym.Loc
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc
variable {O K : Type} [CommRing O] [Field K] [Algebra O K] {Δ τ : K}
variable (O) in

def mulE (y : (EL Δ τ)ˣ) : Sp Δ τ ≃ₗ[O] Sp Δ τ where
  toFun x := (x.1, y * x.2)
  invFun x := (x.1, (y⁻¹ : (EL Δ τ)ˣ) * x.2)
  map_add' a b := by simp [mul_add]
  map_smul' a b := by
    refine Prod.ext rfl ?_
    change (y : EL Δ τ) * (a • b.2) = a • ((y : EL Δ τ) * b.2)
    rw [← algebraMap_smul K a b.2, ← algebraMap_smul K a, mul_smul_comm]
  left_inv x := by simp
  right_inv x := by simp
end UpperTheory.V.Z.Sym.Loc


