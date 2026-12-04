-- Prove2me | solution 1 for GroundTheory.ProfCoh.cupPairing_zmodH0Class
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-04T07:30:38.550576+00:00
-- url     : https://prove2.me/submissions/2211f0b9-4271-4500-9008-8062ccf43b41

import Mathlib
import Definitions.hex_88.hex_9d.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_InducedDual
import Definitions.hex_87.hex_ec.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_TensorHomZmodDualIsoZmodMulPairing
import Definitions.hex_fa.hex_00.Def_GroundTheory_ProfiniteCohomology_CupProducts_CohomologyMapRightUnitorCupUnitClass
import Definitions.hex_01.hex_e5.Def_GroundTheory_ProfiniteCohomology_Characters
import Definitions.hex_55.hex_7f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Induced
import Theorems.hex_a2.hex_8b.Thm_GroundTheory_ProfCoh_unitHom_tensorHom_zmodMulPairing
import Theorems.hex_0d.hex_c9.Thm_GroundTheory_ProfCoh_cohomologyMap_cupPairing
import Theorems.hex_7e.hex_91.Thm_GroundTheory_ProfCoh_cohomologyMap_leftUnitor_unitClass_cup
import Theorems.hex_8b.hex_6e.Thm_GroundTheory_ProfCoh_cupPairing_apply
import Theorems.hex_04.hex_2c.Thm_GroundTheory_ProfCoh_cupPairing_cohomologyMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {H : Type u} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] {n : ℕ}
variable [NeZero n] (D' : Rep.{u} (ULift.{u} ℤ) H) [IsDiscreteRep D'] (hD : ∀ d : D', n • d = 0)
namespace GroundTheory.ProfCoh
theorem _root_.solution (h : 0 + 2 = 2) (a : ZMod n) (y : cohomology D' 2) :
    cupPairing (zmodMulPairing n D' hD) h (zmodH0Class a) y = a.val • y := by
  have e := cupPairing_cohomologyMap (zmodMulPairing n D' hD)
    (unitHom (zmodRep.{u} H n) (ULift.up a) fun g => zmodRep_ρ_apply g _) (𝟙 D') h unitClass y
  rw [cohomologyMap_id] at e
  change cupPairing (zmodMulPairing n D' hD) h (zmodH0Class a) y = _ at e
  rw [e, unitHom_tensorHom_zmodMulPairing, ← cohomologyMap_cupPairing, cupPairing_apply,
    cohomologyMap_leftUnitor_unitClass_cup, cohomologyMap_nsmul_id]
  rfl
end GroundTheory.ProfCoh
