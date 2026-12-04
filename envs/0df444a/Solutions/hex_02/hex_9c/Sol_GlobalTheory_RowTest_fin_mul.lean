-- Prove2me | solution 1 for GlobalTheory.RowTest.fin_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T09:30:10.036487+00:00
-- url     : https://prove2.me/submissions/b01ecd2d-fc21-48a1-8738-06ffb6c59771

import Mathlib
import Definitions.hex_5b.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapT
import Definitions.hex_5f.hex_1b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_InvVolConjLevelOne
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsTestLatUnique
import Definitions.hex_3e.hex_4d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotRelZero
import Definitions.hex_d3.hex_31.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_LevelPlusSubgroup
import Definitions.hex_7b.hex_a2.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_ExistsMatchOver
import Theorems.hex_08.hex_d0.Thm_Formalism_L2_Pj_OverLa_bc
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_4e.hex_4c.Thm_GlobalTheory_FunObj_TestLatModel_finE_rat
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj
open GlobalTheory.IndefiniteRowSideFullHecke.LevelPlusSubgroup (coefPlus posDef_dual rowForm Cols)
open GlobalTheory GlobalTheory.RowTest
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc} (θ : InfFam D)
namespace GlobalTheory.RowTest
theorem _root_.solution (γ : GQ (Xp G)) (γE : UR D.sp.cm (Xp G).gram) (hm : Bridge.IsRatMat (Xp G) γ γE.1) (g k : Bridge.Gf (Xp G)) :
    Formalism.UG.bc (Lev.swapAE D) (Bridge.ratF (Xp G) γ * g * k).1 =
      ratIn G γE * Formalism.UG.bc (Lev.swapAE D) g.1 * Formalism.UG.bc (Lev.swapAE D) k.1 := by
  rw [← TestLatModel.finE_rat γ γE hm, Subgroup.coe_mul, Subgroup.coe_mul, map_mul, map_mul]
  rfl
end GlobalTheory.RowTest
