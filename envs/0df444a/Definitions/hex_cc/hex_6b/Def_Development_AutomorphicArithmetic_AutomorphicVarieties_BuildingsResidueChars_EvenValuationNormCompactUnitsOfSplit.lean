-- Prove2me | Definitions.hex_cc.hex_6b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EvenValuationNormCompactUnitsOfSplit
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_EvenValuationNormCompactUnitsOfSplit
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T18:21:37.37799+00:00
-- url     : https://prove2.me/theorems/cc6b45db-f9f4-5f2f-8dca-f849f141bba8
-- title:
--   Even Valuation Norm Compact Units Of Split
-- statement:
--   Definitions and structural lemmas for Even Valuation Norm Compact Units Of Split, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/EvenValuationNormCompactUnitsOfSplit.lean

import Definitions.hex_4c.hex_43.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_LocalHermitianForms_IrreducibleParity_Fv
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open QuadraticAlgebra UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Loc UpperTheory.V.Z.Sym.Loc.PS
section SlopeTestRemainingChoices
variable {K : Type} [Field K] {τ r r' : K}
def phiK (τ r : K) (h : r * r = -1 + τ * r) : Etau K τ →ₐ[K] K where
  toFun x := x.re + x.im * r
  map_one' := by simp [QuadraticAlgebra.re_one, QuadraticAlgebra.im_one]
  map_mul' x y := by
    simp only [QuadraticAlgebra.re_mul, QuadraticAlgebra.im_mul]
    linear_combination (-(x.im * y.im)) * h
  map_zero' := by simp
  map_add' x y := by simp only [QuadraticAlgebra.re_add, QuadraticAlgebra.im_add]; ring
  commutes' a := by simp [QuadraticAlgebra.algebraMap_eq]
end SlopeTestRemainingChoices


