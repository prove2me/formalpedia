-- Prove2me | solution 1 for GlobalTheory.FormalPic.fpull_eq_iff
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T15:53:57.970637+00:00
-- url     : https://prove2.me/submissions/857feb60-2a7e-4d0c-8f23-7699eb6a8696

import Mathlib
import Definitions.hex_d4.hex_79.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ClsLinCombSingle
import Definitions.hex_e2.hex_16.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToNatLengthEqRangeAddRange
import Definitions.hex_30.hex_bb.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_ExistsFormOfEqRatioPowMul
import Definitions.hex_73.hex_6e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_FormalTwistingNeTrivial
import Theorems.hex_77.hex_35.Thm_GlobalTheory_FormalPic_fpull_smallCls
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
namespace GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
end GlobalTheory.FormalPic
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CechPic GlobalTheory.Vert
open GlobalTheory GlobalTheory.FormalPic
variable {X : ℕ → Scheme.{0}} (i : ∀ e, X e ⟶ X (e + 1))
variable {i}
variable {Y Y' : Scheme.{0}} (q : ∀ e, X e ⟶ Y) (hq : ∀ e, i e ≫ q (e + 1) = q e)
theorem solution (q' : ∀ e, X e ⟶ Y') (hq' : ∀ e, i e ≫ q' (e + 1) = q' e) {L : LB Y} (hL : L.IsLB) {M : LB Y'}
    (hM : M.IsLB) : fpull q hq (smallCls L hL) = fpull q' hq' (smallCls M hM) ↔
      ∃ u : ∀ e, LB.Iso (L.pull (q e)) (M.pull (q' e)), (∀ e, (u e).IsGen) ∧
        FLB.Compat (L := FLB.ofPull q hq L hL) (M := FLB.ofPull q' hq' M hM) u := by
  rw [fpull_smallCls, fpull_smallCls, fcls_eq_iff]; rfl
