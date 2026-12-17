-- Prove2me | solution 1 for GlobalTheory.Vert.FlagPairPull.cls_div_pairPull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T18:45:14.365112+00:00
-- url     : https://prove2.me/submissions/170cfee8-85a3-418f-88e1-96cf30fd83d2

import Mathlib
import Definitions.hex_cd.hex_fa.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GlobalHeightBoundIffAtGoodPrimes
import Definitions.hex_f7.hex_5f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToKnownTheoremsOf
import Definitions.hex_92.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BcDensEqOfGram
import Definitions.hex_1f.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClsDivPullEqVPull
import Definitions.hex_46.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlagPairPullback
import Theorems.hex_03.hex_46.Thm_GlobalTheory_Vert_FlagPairPull_cls_div_mapIso
import Theorems.hex_86.hex_d4.Thm_GlobalTheory_Vert_FlagPairPull_grIso_pairPull
import Theorems.hex_e9.hex_f8.Thm_Formalism_L2_Host_HChar_HasInfQ_div
import Theorems.hex_46.hex_8e.Thm_Formalism_L2_Host_HChar_HasInf_div
import Theorems.hex_82.hex_88.Thm_Formalism_L2_Host_HChar_ResEta_div
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_3f.hex_3d.Thm_GlobalTheory_SS_Translates_Ext_div
import Theorems.hex_1b.hex_f1.Thm_GlobalTheory_SectionCount_PolyHom_div
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_75.hex_4c.Thm_GlobalTheory_Vert_DivPull_cls_div_pull
import Theorems.hex_a5.hex_e9.Thm_GlobalTheory_Vert_Model_GenIso_cls_div_trans
import Theorems.hex_78.hex_42.Thm_GlobalTheory_WeightGen_HasGen_div
import Theorems.hex_82.hex_e4.Thm_GlobalTheory_ZH_RatModel_IsHom_div


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh GlobalTheory.CechPic
open GlobalTheory.VB (IsVB IsFrame Chart det)
open GlobalTheory GlobalTheory.Vert GlobalTheory.Vert.FlagPairPull
open GlobalTheory.Vert.Model
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
variable {B B₁ : Model O} {h : B₁.X ⟶ B.X} (hh : h ≫ B.str = B₁.str)
variable {E E' : B.X.Modules} {φ : B.GenIso E E'} {N : ℕ}
namespace GlobalTheory.Vert.FlagPairPull
theorem _root_.solution (P : FlagPair φ N) (i : Fin N) :
    ((pairPull hh P).div i).cls = vPull hh (P.div i).cls := by
  rw [FlagPair.div, grIso_pairPull,
    GenIso.cls_div_trans (hE' := (P.fl.isVB_gr i).pullback h),
    GenIso.cls_div_trans (hE' := (P.fl'.isVB_gr i).pullback h), ← Functor.mapIso_symm,
    cls_div_mapIso, cls_div_mapIso, DivPull.cls_div_pull, zero_add, add_zero]
  rfl
end GlobalTheory.Vert.FlagPairPull
