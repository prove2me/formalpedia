-- Prove2me | solution 1 for UpperTheory.Gal.Int.Cong.map_intU
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:39:16.03275+00:00
-- url     : https://prove2.me/submissions/86fe6a06-e7aa-44ba-b5f2-70e5a5d514e5

import Definitions.hex_e9.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_LimWPhi
import Definitions.hex_0c.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelAwayAdapted
import Definitions.hex_67.hex_74.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IntegralStructures_CongruenceOddLevel_OpenCompactMap
import Theorems.hex_f9.hex_39.Thm_GlobalTheory_Cong_AdaptLev_KGL_le_map
import Theorems.hex_3e.hex_8e.Thm_GlobalTheory_Cong_AdaptLev_mem_intU
import Theorems.hex_8e.hex_09.Thm_GlobalTheory_Cong_not_apart_self
import Theorems.hex_18.hex_69.Thm_GlobalTheory_IndefiniteRowSideFullHecke_ClassZetaValuationBounds_ToricDenominatorLevel_exact
import Theorems.hex_27.hex_23.Thm_GlobalTheory_InertTrivial_Gen_intU
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_7d.hex_e7.Thm_GroundTheory_LocalField_FormalGroup_IsTwistedLift_map
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory.GalCut GlobalTheory.UnitaryBC GlobalTheory.Cong GlobalTheory.CongL GlobalTheory.CongW
open GlobalTheory.Cong.AdaptLev
open UpperTheory UpperTheory.Gal UpperTheory.Gal.Int UpperTheory.Gal.Int.Cong
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {a : ℕ}
namespace UpperTheory.Gal.Int.Cong
theorem _root_.solution {w : HeightOneSpectrum (𝓞 E)} (hw : IsSplitAt w) : (intU a w).map (cLoc w) = GlobalTheory.LFun.KGL w a := by
  refine le_antisymm ?_ (KGL_le_map hw)
  rintro _ ⟨x, hx, rfl⟩
  exact (mem_intU.1 hx).2 w (not_apart_self w)
end UpperTheory.Gal.Int.Cong
