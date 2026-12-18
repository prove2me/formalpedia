-- Prove2me | Definitions.hex_54.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagPairGenericIso
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFlagPairGenericIso
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-17T22:35:13.375332+00:00
-- url     : https://prove2.me/theorems/54e375c3-0d54-56fd-a87a-01944f762f7e
-- title:
--   Exists Flag Pair Generic Iso
-- statement:
--   Definitions and structural lemmas for Exists Flag Pair Generic Iso, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFlagPairGenericIso.lean

import Mathlib
import Definitions.hex_6b.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTriSelf
import Definitions.hex_84.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsoOfSubbundleSameRankStatement
import Definitions.hex_59.hex_80.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsSubbundleCompIsIso
import Definitions.hex_8a.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AppInjectiveOfFrames
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_58.hex_6b.Thm_Formalism_L2_Pj_FrCov_Rl_map
import Theorems.hex_d8.hex_ff.Thm_GlobalTheory_AbLaw_SecKernel_Computes_refine
import Theorems.hex_a3.hex_a1.Thm_GlobalTheory_AugCot_map_comp
import Theorems.hex_c4.hex_c3.Thm_GlobalTheory_Conormal_map_comp
import Theorems.hex_9b.hex_a3.Thm_GlobalTheory_CubeLift_Cub_step
import Theorems.hex_f6.hex_ff.Thm_GlobalTheory_DiffVanish_map
import Theorems.hex_8a.hex_18.Thm_GlobalTheory_Ex_CoordSeries_comp_inv_eq
import Theorems.hex_a7.hex_fa.Thm_GlobalTheory_FinEt_IsSplitOfRank_succ
import Theorems.hex_5c.hex_ce.Thm_GlobalTheory_FormalIsogeny_FiniteReduction_map
import Theorems.hex_a3.hex_58.Thm_GlobalTheory_FormalPoint_HasCoords_succ
import Theorems.hex_fe.hex_78.Thm_GlobalTheory_GenericFreeness_QuotientsFreeAway_step
import Theorems.hex_54.hex_21.Thm_GlobalTheory_GrBundle_isSubbundle_comp_isIso
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
import Theorems.hex_27.hex_e5.Thm_GlobalTheory_ModelSum_map_comp
import Theorems.hex_1d.hex_42.Thm_GlobalTheory_MorAlgTower_step_comm
import Theorems.hex_ea.hex_24.Thm_GlobalTheory_PolSpread_Spreads_step
import Theorems.hex_4e.hex_b3.Thm_GlobalTheory_PowerPullback_backward
import Theorems.hex_ad.hex_0d.Thm_GlobalTheory_SS_Slope_step
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_e4.hex_94.Thm_GlobalTheory_SerreTorsion_step
import Theorems.hex_d0.hex_64.Thm_GlobalTheory_Serre_Lie_map_comp
import Theorems.hex_76.hex_d9.Thm_GlobalTheory_ShFam_FinalTheorems_gen
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_65.hex_09.Thm_GlobalTheory_SimLift_step
import Theorems.hex_6c.hex_e5.Thm_GlobalTheory_SmallExtLift_Rel_gen
import Theorems.hex_5d.hex_b4.Thm_GlobalTheory_Specialise_Specializes_change
import Theorems.hex_60.hex_32.Thm_GlobalTheory_Specialise_Specializes_map
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_68.hex_73.Thm_GlobalTheory_SubPull_isSubbundle_pullback
import Theorems.hex_89.hex_b0.Thm_GlobalTheory_T_iso_of_subbundle_same_rank
import Theorems.hex_45.hex_d7.Thm_GlobalTheory_ThickIso_Rel_succ
import Theorems.hex_d8.hex_58.Thm_GlobalTheory_UU_RedOnto_Coords_succ
import Theorems.hex_d4.hex_a1.Thm_GlobalTheory_VB_IsFrame_isVB
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback
import Theorems.hex_21.hex_62.Thm_GlobalTheory_VMetric_IsCInf_map
import Theorems.hex_a3.hex_17.Thm_GlobalTheory_ZH_FibTorus_gen
import Theorems.hex_29.hex_3e.Thm_GlobalTheory_ZH_TwSec_Cob_refine
import Theorems.hex_f8.hex_0e.Thm_GlobalTheory_ZJ_TestNorm_IsLift_gen
import Theorems.hex_17.hex_1c.Thm_GlobalTheory_powGr_map_comp
import Theorems.hex_e7.hex_49.Thm_ReciprocityTheory_ChartRestriction_G_DVR_HasGen_gen
import Theorems.hex_e3.hex_3a.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_pair
import Theorems.hex_fe.hex_de.Thm_ReciprocityTheory_L2DbarEstimates_E_pair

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
open GlobalTheory GlobalTheory.VB GlobalTheory.Vert GlobalTheory.TriFrame GlobalTheory.FlagCell
open GlobalTheory.Twist (resM)
open Formalism.MainNotions.DIV.Cons (intO SCF)
namespace GlobalTheory.FlagPairOfHom
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {B : Vert.Model O}
  {E E' : B.X.Modules} (ψ : E' ⟶ E) [IsIso (B.genRes.map ψ)] {r : ℕ} {fl : Vert.Flag E r}
  {fl' : Vert.Flag E' r} (a : ∀ i, fl'.F i ⟶ fl.F i) (ha : ∀ i, a i ≫ fl.ι i = fl'.ι i ≫ ψ)
include ha in

theorem isIso_genRes_map (i : Fin (r + 1)) : IsIso (B.genRes.map (a i)) := by
  haveI : Nonempty B.gen := ⟨⟨_, B.genericPoint_mem_gen⟩⟩
  haveI : IsIntegral B.gen.toScheme := isIntegral_of_isOpenImmersion B.gen.ι
  refine GlobalTheory.T.iso_of_subbundle_same_rank B.gen.toScheme _ _ _ i (B.genRes.map (fl.ι i)) _
    ((fl.isVB i).pullback _) ((fl'.isVB i).pullback _) inferInstance ?_
  rw [← Functor.map_comp, ha, Functor.map_comp]
  exact GrBundle.isSubbundle_comp_isIso
    (SubPull.isSubbundle_pullback _ _ B.gen.ι _ _ (fl'.ι i) i (fl'.isVB i) (fl'.isSubbundle i)) _
include ha in

theorem step_comm (i : Fin r) : fl'.step i ≫ a i.succ = a i.castSucc ≫ fl.step i := by
  rw [← cancel_mono (fl.ι i.succ), Category.assoc, Category.assoc, Vert.Flag.step_ι, ha, ha,
    Vert.Flag.step_ι_assoc]
def pair : Vert.Model.FlagPair (Vert.Model.GenIso.ofHom ψ) r where
  fl := fl
  fl' := fl'
  gen i :=
    haveI := isIso_genRes_map ψ a ha i
    Vert.Model.GenIso.ofHom (a i)
  gen_ι i := by
    rw [← Iso.eq_inv_comp, ← Category.assoc, ← Iso.comp_inv_eq]
    change B.genRes.map (fl'.ι i) ≫ B.genRes.map ψ = B.genRes.map (a i) ≫ B.genRes.map (fl.ι i)
    rw [← Functor.map_comp, ← Functor.map_comp, ha]
def grMap (i : Fin r) : fl'.gr i ⟶ fl.gr i :=
  cokernel.map (fl'.step i) (fl.step i) (a i.castSucc) (a i.succ) (step_comm ψ a ha i)
end GlobalTheory.FlagPairOfHom


