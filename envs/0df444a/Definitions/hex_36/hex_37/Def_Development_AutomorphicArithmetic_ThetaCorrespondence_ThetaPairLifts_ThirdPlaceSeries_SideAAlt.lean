-- Prove2me | Definitions.hex_36.hex_37.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SideAAlt
-- name    : Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_SideAAlt
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T14:27:17.163825+00:00
-- url     : https://prove2.me/theorems/36370845-a3a0-57b4-958c-6a1dfeb61bc4
-- title:
--   Side AAlt
-- statement:
--   Definitions and structural lemmas for Side AAlt, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/ThetaPairLifts/ThirdPlaceSeries/SideAAlt.lean

import Definitions.hex_43.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ChoiceSide
import Definitions.hex_68.hex_78.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_CohomologicalCsdTempered
import Definitions.hex_fe.hex_7e.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_ThetaPairLifts_ThirdPlaceSeries_HeckeOpen
import Definitions.hex_6f.hex_50.Def_Development_AutomorphicArithmetic_Foundations_LocalLanglands_IsRecTOfIsRec
import Theorems.hex_3f.hex_bb.Thm_CrisAway_Bridge_CrisLoc_CrisAwayLemmas_away
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_30.hex_e9.Thm_Formalism_FourierDecayAlt_P_NFRadRedS_wd
import Theorems.hex_9f.hex_89.Thm_Formalism_FourierDecayAlt_P_Ux11_loc
import Theorems.hex_e6.hex_ba.Thm_Formalism_FrobeniusOrbits_Final_frob
import Theorems.hex_8c.hex_42.Thm_Formalism_HC_Der_frob
import Theorems.hex_3d.hex_98.Thm_Formalism_HN_satR
import Theorems.hex_ce.hex_09.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_Herm4_iso
import Theorems.hex_e6.hex_f9.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_FS_PLat_iso
import Theorems.hex_be.hex_76.Thm_Formalism_MainNotions_OrbitPlaces_KG_loc
import Theorems.hex_be.hex_82.Thm_GlobalTheory_AmpleLocal_Gen_loc
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_86.hex_a1.Thm_GlobalTheory_CuspRep_ParLaws_unr_iff
import Theorems.hex_bb.hex_6d.Thm_GlobalTheory_Fc_Link_host
import Theorems.hex_da.hex_a8.Thm_GlobalTheory_Fc_Row0_row
import Theorems.hex_09.hex_35.Thm_GlobalTheory_Fc_RowE_row
import Theorems.hex_da.hex_dd.Thm_GlobalTheory_FinWeil_IsHeis_iso
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_fa.hex_e9.Thm_GlobalTheory_GLp_Supp_lab_eq
import Theorems.hex_8d.hex_a4.Thm_GlobalTheory_GLq_Label_lab_eq
import Theorems.hex_4c.hex_7e.Thm_GlobalTheory_HeckeGal_IsLAdicOf_frob
import Theorems.hex_ee.hex_b1.Thm_GlobalTheory_HeckeGal_IsLAdicOf_unr_iff
import Theorems.hex_ec.hex_67.Thm_GlobalTheory_IsSiegel_mk
import Theorems.hex_4b.hex_0a.Thm_GlobalTheory_KeyFam_GeomInt_away
import Theorems.hex_a2.hex_2e.Thm_GlobalTheory_KuennethOne_loc
import Theorems.hex_7c.hex_a0.Thm_GlobalTheory_LayerMove_Mv_au
import Theorems.hex_4e.hex_19.Thm_GlobalTheory_OneBasis_ShortSum_surj
import Theorems.hex_f0.hex_4d.Thm_GlobalTheory_SpreadGeneric_Near_away
import Theorems.hex_6b.hex_5e.Thm_GlobalTheory_SqZero_IsLieBasisOver_away
import Theorems.hex_7a.hex_d3.Thm_GlobalTheory_TUniq_MapBy_lab
import Theorems.hex_35.hex_d4.Thm_GlobalTheory_WeightGen_HasGen_iso
import Theorems.hex_70.hex_48.Thm_GlobalTheory_WeilDeligne_IsFrobSS_iso
import Theorems.hex_fc.hex_0c.Thm_GlobalTheory_ZM_NearBuild_Den_loc
import Theorems.hex_96.hex_4a.Thm_ReciprocityTheory_L2DbarEstimates_I_tw
import Theorems.hex_b7.hex_28.Thm_ReciprocityTheory_L2DbarEstimates_tw

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 200000
section
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.Host GlobalTheory.EX GlobalTheory.EX.OB GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Top GlobalTheory.Mem.Top.GroupRetwisting GlobalTheory.Mem.Top.Bl NumberField IsDedekindDomain
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.HeightCounting.Up GlobalTheory.Mem.SRe GlobalTheory.Mem.R3.Rw
open GlobalTheory.HeightCounting GlobalTheory.Mem.R3.Tr
noncomputable section
namespace GlobalTheory.LayerMove
set_option maxHeartbeats 4000000
variable {D : D7} (m : Mv D) {hL : _root_.UpperTheory.Zero.LLC.RecTExists}
def Mv.sideA_alt {cf : CharFrame D} {jE : D.host.E →+* Qb} (A : _root_.GlobalTheory.HeightCounting.CharFrameHostEmbedding D cf jE) : _root_.GlobalTheory.HeightCounting.CharFrameHostEmbedding m.D (m.cf cf) jE := @_root_.GlobalTheory.HeightCounting.CharFrameHostEmbedding.mk (_) (_) (_)
    (bare := (by with_unfolding_all exact (A.bare :)))
    (wdT := (by with_unfolding_all exact (A.wdT :)))
    (lab := (by with_unfolding_all exact (A.lab :)))
    (chr := @_root_.GlobalTheory.HeightCounting.CharSide.mk (_) (_)
      (e1 := (by with_unfolding_all exact (A.chr.e1 :)))
      (unr_iff := (by with_unfolding_all exact (A.chr.unr_iff :)))
      (frob := (by with_unfolding_all exact (A.chr.frob :)))
      (tw := (by with_unfolding_all exact (A.chr.tw :)))
      (infG := (by with_unfolding_all exact (A.chr.infG :)))
      (csd := (by with_unfolding_all exact (A.chr.csd :)))
      (etaT := (by with_unfolding_all exact (A.chr.etaT :)))
      (etaTinv := (by with_unfolding_all exact (A.chr.etaTinv :)))
      (plGw := (by with_unfolding_all exact (A.chr.plGw :))))
    (row := @_root_.GlobalTheory.HeightCounting.RowSide.mk (_)
      (locR := (by with_unfolding_all exact (A.row.locR :)))
      (satR := (by with_unfolding_all exact (A.row.satR :)))
      (lab_eq := (by with_unfolding_all exact (A.row.lab_eq :))))
    (pl := @_root_.GlobalTheory.HeightCounting.PlSide.mk (_)
      (ι := (by with_unfolding_all exact (A.pl.ι :)))
      (ι_w := (by with_unfolding_all exact (A.pl.ι_w :)))
      (plB := (by with_unfolding_all exact (A.pl.plB :)))
      (plB_eq := (by with_unfolding_all exact (A.pl.plB_eq :)))
      (plκ := (by with_unfolding_all exact (A.pl.plκ :))))
    (iota := (by with_unfolding_all exact (A.iota :)))
    (wd := @_root_.GlobalTheory.HeightCounting.WDSide.mk (_) (_)
      (wdOf := (by with_unfolding_all exact (A.wd.wdOf :)))
      (wdOf_dim := (by with_unfolding_all exact (A.wd.wdOf_dim :)))
      (wdOf_unr := (by with_unfolding_all exact (A.wd.wdOf_unr :)))
      (wdOf_frob := (by with_unfolding_all exact (A.wd.wdOf_frob :)))
      (wdOf_ine := (by with_unfolding_all exact (A.wd.wdOf_ine :)))
      (wdOf_mono0 := (by with_unfolding_all exact (A.wd.wdOf_mono0 :)))
      (IsCrysW := (by with_unfolding_all exact (A.wd.IsCrysW :)))
      (IsPotCrysW := (by with_unfolding_all exact (A.wd.IsPotCrysW :)))
      (IsdRW := (by with_unfolding_all exact (A.wd.IsdRW :)))
      (jumpsW := (by with_unfolding_all exact (A.wd.jumpsW :)))
      (wdOf_unrL := (by with_unfolding_all exact (A.wd.wdOf_unrL :)))
      (wdOf_mono0L := (by with_unfolding_all exact (A.wd.wdOf_mono0L :)))
      (away := (by with_unfolding_all exact (A.wd.away :)))
      (above := (by with_unfolding_all exact (A.wd.above :)))
      (loc := (by with_unfolding_all exact (A.wd.loc :))))
    (grp := @_root_.GlobalTheory.HeightCounting.GrpSide.mk (_)
      (tA := (by with_unfolding_all exact (A.grp.tA :)))
      (tκ := (by with_unfolding_all exact (A.grp.tκ :)))
      (teichC_def := (by with_unfolding_all exact (A.grp.teichC_def :)))
      (ζ := (by with_unfolding_all exact (A.grp.ζ :)))
      (ζ_gen := (by with_unfolding_all exact (A.grp.ζ_gen :)))
      (O := (by with_unfolding_all exact (A.grp.O :)))
      (eSer_def := (by with_unfolding_all exact (A.grp.eSer_def :)))
      (kv := (by with_unfolding_all exact (A.grp.kv :)))
      (tg_tame := (by with_unfolding_all exact (A.grp.tg_tame :)))
      (O_equiv := (by with_unfolding_all exact (A.grp.O_equiv :)))
      (O_tw := (by with_unfolding_all exact (A.grp.O_tw :))))
    (par := @_root_.GlobalTheory.HeightCounting.ParSide.mk (_) (_)
      (eM := (by with_unfolding_all exact (A.par.eM :)))
      (eM_K := (by with_unfolding_all exact (A.par.eM_K :)))
      (eP := (by with_unfolding_all exact (A.par.eP :)))
      (locPar_def := (by with_unfolding_all exact (A.par.locPar_def :))))
    (au := @_root_.GlobalTheory.HeightCounting.AUSideAlt.mk (_)
      (cls := (by with_unfolding_all exact (A.au.cls :)))
      (surj := (by with_unfolding_all exact (A.au.surj :)))
      (iso := (by with_unfolding_all exact (A.au.iso :)))
      (mult := (by with_unfolding_all exact (A.au.mult :)))
      (sph := (by with_unfolding_all exact (A.au.sph :)))
      (sat := (by with_unfolding_all exact (A.au.sat :)))
      (clsWt := (by with_unfolding_all exact (A.au.clsWt :)))
      (surjWt := (by with_unfolding_all exact (A.au.surjWt :)))
      (isoWt := (by with_unfolding_all exact (A.au.isoWt :)))
      (wt := (by with_unfolding_all exact (A.au.wt :)))
      (infW := (by with_unfolding_all exact (A.au.infW :)))
      (locUnr := (by with_unfolding_all exact (A.au.locUnr :)))
      (locPol := (by with_unfolding_all exact (A.au.locPol :))))
    (chiT := (by with_unfolding_all exact (A.chiT :)))
section
end
section
end
end GlobalTheory.LayerMove
end
end


