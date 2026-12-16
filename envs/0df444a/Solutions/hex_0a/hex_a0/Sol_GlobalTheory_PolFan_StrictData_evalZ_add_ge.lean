-- Prove2me | solution 1 for GlobalTheory.PolFan.StrictData.evalZ_add_ge
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-16T11:19:30.955706+00:00
-- url     : https://prove2.me/submissions/cf8822c0-0fd0-47fb-81b8-d397db4c20a0

import Mathlib
import Definitions.hex_b8.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StarDepthToFunNonneg
import Definitions.hex_bf.hex_be.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EllEqOfInRCone
import Definitions.hex_ce.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsCommonDenominatorStrictnessSmoothFan
import Definitions.hex_e7.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsMultCellsAmongOfIsPolyFan
import Definitions.hex_3d.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyFanFaceCutByIntLinearFormIsCell
import Definitions.hex_22.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LinearFormFromFinsupp
import Definitions.hex_be.hex_90.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUniformStrictnessAndFaceCutBounds
import Theorems.hex_e1.hex_05.Thm_GlobalTheory_PolFan_StrictData_toReal_add
import Theorems.hex_b5.hex_d1.Thm_GlobalTheory_PolFan_StrictData_toReal_mem_psdCone
import Theorems.hex_d8.hex_3e.Thm_GlobalTheory_PolFan_StrictData_evalZ_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan GlobalTheory.PolCell
noncomputable section
open GlobalTheory GlobalTheory.PolFan GlobalTheory.PolFan.StrictData
variable {O : Type} [CommRing O] [IsDedekindDomain O] [CharZero O] [Module.Finite ℤ O] {bar : O → O} {φ : InvFun O}
  {X : Type} [AddCommGroup X] [Module O X] [Module.Finite O X]
namespace GlobalTheory.PolFan.StrictData
theorem _root_.solution (hP : IsPolyFanOn bar φ X) {β β' : LinearMap.BilinForm ℤ X} (hβ : β ∈ balForms bar X)
    (hp : ∀ y, 0 ≤ β y y) (hβ' : β' ∈ balForms bar X) (hp' : ∀ y, 0 ≤ β' y y) :
    φ.evalZ β + φ.evalZ β' ≤ φ.evalZ (β + β') := by
  rw [evalZ_eq, evalZ_eq, evalZ_eq, toReal_add]
  exact hP.superadd _ (toReal_mem_psdCone hβ hp) _ (toReal_mem_psdCone hβ' hp')
end GlobalTheory.PolFan.StrictData
