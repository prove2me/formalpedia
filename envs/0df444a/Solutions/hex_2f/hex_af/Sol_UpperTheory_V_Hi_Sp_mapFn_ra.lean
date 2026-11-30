-- Prove2me | solution 1 for UpperTheory.V.Hi.Sp.mapFn_ra
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:17:31.186991+00:00
-- url     : https://prove2.me/submissions/5d97dd6a-71bf-47f4-add2-8285484815a4

import Definitions.hex_8a.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_SpIntMulVec
import Definitions.hex_e2.hex_65.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_CtrlOrd
import Definitions.hex_4e.hex_26.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_ClFinMulVec
import Definitions.hex_72.hex_58.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_OrdBCMapOrd
import Definitions.hex_7c.hex_6e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_FnIndep
import Definitions.hex_91.hex_72.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_UOpNat
import Definitions.hex_bc.hex_aa.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_HeckeFixedLevelSpaces_FreeMap
import Theorems.hex_60.hex_99.Thm_UpperTheory_V_AlgebraTools_AnnihilatorQuotientFinite_towerProj_towerMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] UpperTheory.V.AlgebraTools.AnnihilatorQuotientFinite.towerProj_towerMap



set_option autoImplicit false
open IsLocalRing Matrix UpperTheory.V.Hi
open UpperTheory UpperTheory.V UpperTheory.V.Hi UpperTheory.V.Hi.Sp
variable {Γ Ga Gp : Type} [Group Γ] [Group Ga] [Group Gp] (X : Frame Γ Ga Gp)
namespace UpperTheory.V.Hi.Sp
theorem _root_.solution {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {m : ℕ} (τ : X.Ub →* GL (Fin m) A) (u : X.Ub)
    (f : X.Fn A m) : X.mapFn (B := B) (X.ra τ u f) =
      X.ra ((Matrix.GeneralLinearGroup.map (algebraMap A B)).comp τ) u (X.mapFn f) := by
  funext g i
  simp only [Frame.mapFn, Frame.ra, LinearMap.coe_mk, AddHom.coe_mk, MonoidHom.coe_comp, Function.comp_apply,
    MonoidHom.coe_mk, OneHom.coe_mk]
  rw [RingHom.map_mulVec]
  rfl
end UpperTheory.V.Hi.Sp
