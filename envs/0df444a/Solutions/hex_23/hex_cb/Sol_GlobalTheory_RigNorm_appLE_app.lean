-- Prove2me | solution 1 for GlobalTheory.RigNorm.appLE_app
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-27T13:09:18.101959+00:00
-- url     : https://prove2.me/submissions/2af82f2f-0384-4924-8877-54c58c04c374

import Definitions.hex_9b.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WchartCompLe
import Definitions.hex_56.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRescaledLineBundlePowerIsoGenerator

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EndLoc
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Out
open GlobalTheory.HomFixMat
noncomputable section
open GlobalTheory GlobalTheory.RigNorm
open Opposite TopologicalSpace
namespace GlobalTheory.RigNorm
theorem _root_.solution {X Y Z : Scheme.{0}} (h : X ⟶ Y) (k : Y ⟶ Z) {U : Z.Opens} {W : X.Opens}
    (e : W ≤ h ⁻¹ᵁ (k ⁻¹ᵁ U)) (x : Γ(Z, U)) :
    (h.appLE (k ⁻¹ᵁ U) W e).hom ((k.app U).hom x) = ((h ≫ k).appLE U W (e.trans fun _ hy => hy)).hom x := by
  rw [Scheme.Hom.comp_appLE]; rfl
end GlobalTheory.RigNorm
