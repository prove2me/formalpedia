-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.GR.submodule_eq_of_hasLen_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T00:20:46.693977+00:00
-- url     : https://prove2.me/submissions/ff831e4b-0c51-4dc9-931f-53d290a0cb77

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_9c.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_DetUpdateRowDiagonal
import Definitions.hex_20.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LatticeLengthMonoStrict
import Theorems.hex_b6.hex_3d.Thm_PositivityTheory_HtPt_Rh_len_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR
namespace GlobalTheory.CompanionTheory.Ar.GR
theorem _root_.solution : ∀ (C : Type) [Field C] (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C], v.Integers R → ∀ (ι : Type) [Fintype ι] (L L' : Submodule R (ι → R)), L ≤ L' → ∀ x y : NNReal, x ≠ 0 → HasLen v R ((ι → R) ⧸ L) x → HasLen v R ((ι → R) ⧸ L') y → x ≤ y ∧ (x = y → L = L') :=
  @PositivityTheory.HtPt.Rh.len_eq
end GlobalTheory.CompanionTheory.Ar.GR
