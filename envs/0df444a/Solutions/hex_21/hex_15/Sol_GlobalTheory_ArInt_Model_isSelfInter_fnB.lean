-- Prove2me | solution 1 for GlobalTheory.ArInt.Model.isSelfInter_fnB
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T09:13:57.867705+00:00
-- url     : https://prove2.me/submissions/3f52ed52-9b77-417f-92f8-216293259ece

import Mathlib
import Definitions.hex_e8.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NefFibOfIsNef
import Definitions.hex_f5.hex_d9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GenericPointAsIdeal
import Theorems.hex_3d.hex_9d.Thm_GlobalTheory_ArInt_Model_IsConst_isSelfInter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace Filter Topology MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.CxPts GlobalTheory.Cartier GlobalTheory.ArithBase GlobalTheory.CechPic
open GlobalTheory GlobalTheory.ArInt GlobalTheory.ArInt.Model
variable {L M : HermLB (𝟙 (Sp ℤ))} {s t : ℝ}
namespace GlobalTheory.ArInt.Model
theorem _root_.solution (u : ℝ) :
    (fnB (p := 𝟙 (Sp ℤ)) (fun _ _ => u) (fun _ => cInfAt_const u) fun _ _ _ _ _ _ _ => rfl).IsSelfInter (u / 2) :=
  IsConst.isSelfInter fun _ => ⟨fun _ => trivial, fun _ _ => show u = _ by ring⟩
end GlobalTheory.ArInt.Model
