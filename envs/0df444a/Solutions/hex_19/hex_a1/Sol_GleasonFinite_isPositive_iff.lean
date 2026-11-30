-- Prove2me | solution 1 for GleasonFinite.isPositive_iff
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:00:43.837681+00:00
-- url     : https://prove2.me/submissions/0e5c0124-c41a-4098-afa7-ab36f3c493a5

module
public import Definitions.hex_59.hex_be.Def_GleasonFinite_Defs
public import Definitions.hex_27.hex_c1.Def_GleasonFinite_Gleason_Core
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Definitions.hex_40.hex_83.Def_GleasonFinite_Bridge
public import Theorems.hex_dd.hex_c2.Thm_GleasonFinite_toMat_apply

set_option autoImplicit false
@[expose] public section
public section
open LeanEval.Analysis Module
open scoped ComplexOrder
open GleasonFinite
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  [FiniteDimensional ℂ H]
namespace GleasonFinite
theorem _root_.solution (A : H →L[ℂ] H) :
    A.IsPositive ↔ (toMat A).PosSemidef := by
  rw [toMat_apply, LinearMap.posSemidef_toMatrix_iff,
    ContinuousLinearMap.isPositive_toLinearMap_iff]
end GleasonFinite
