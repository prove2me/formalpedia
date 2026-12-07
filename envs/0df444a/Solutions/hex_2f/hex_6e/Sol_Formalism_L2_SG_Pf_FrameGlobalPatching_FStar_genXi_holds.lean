-- Prove2me | solution 1 for Formalism.L2.SG.Pf.FrameGlobalPatching.FStar.genXi_holds
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T16:48:08.071836+00:00
-- url     : https://prove2.me/submissions/bc8063a3-e1ac-47af-9538-14a3b32e4cb5

import Mathlib
import Definitions.hex_bd.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_GeneratorChange
import Definitions.hex_25.hex_8e.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RowLatOfMove
import Definitions.hex_04.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_FStarLocInB
import Definitions.hex_9f.hex_c5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_AdmissibleLocalPartner
import Theorems.hex_5c.hex_43.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Cm_props
import Theorems.hex_12.hex_7c.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_admissible_local_partner
import Theorems.hex_0b.hex_8f.Thm_P2M_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_locTerm_f__eq_6e62427f46ae
import Theorems.hex_49.hex_07.Thm_Formalism_L2_SG_Pf_FrameGlobalPatching_FStar_Cm_inv_props
import Theorems.hex_56.hex_23.Thm_Formalism_FourierDecayAlt_P_OrbitalIntegralReduction_Sm_mem
import Theorems.hex_e7.hex_77.Thm_Formalism_HermitianLattices_Ext_L3_U0_Dv_mem
import Theorems.hex_37.hex_ff.Thm_Formalism_HermitianLattices_Ext_L3_WCA_InL_mem
import Theorems.hex_90.hex_58.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_comb
import Theorems.hex_2a.hex_bd.Thm_Formalism_L2_SG_Pf_GeneratorChange_comb_one
import Theorems.hex_df.hex_90.Thm_Formalism_L2_SG_Pf_GeneratorChange_gen_change
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.DataCut Formalism.L2.SG.LsDatumB
  Formalism.L2.SG.TermLoc Formalism.L2.SG.Pf.PCount Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Saturated
open Formalism.L2.SG.Pf.AtPt Formalism.L2.SG.Pf.BBTie Formalism.L2.SG.Pf.GeneratorChange
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.FrameGlobalPatching Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (Zd : LocDat D) {u u' : D.what₂.Word} {F0 : FlagG (VS D) D.R.rS (CntLocal.Tn u)}
  {what₂ : Finset (Submodule (𝓞 D.host.E) (VS D).V)}
namespace Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
theorem _root_.solution : GenXi Zd u u' F0 what₂ := by
  intro hrows γ F' p hA1 _ hgen
  have hR := hrows.1 γ.lam γ.mem
  set ξ := admXi D γ.lam (lf D F0) F' with hξdef
  have hu := admissibility_witness_unitriangular γ.lam (lf D F0) F'
  obtain ⟨hii, hii', hi0, hi1⟩ := Cm_inv_props Zd p ξ hu.1 hu.2
  obtain ⟨-, -, hCiO⟩ := Cm_props Zd p ξ⁻¹ hi0 hi1
  obtain ⟨hC0, hC1, hCO⟩ := Cm_props Zd p ξ hu.1 hu.2
  set t₂ := locTerm Zd p γ.lam (lf D F0) F' (Tu D u) (Tu D u') with ht₂
  have e : (⟨lattice₂ D Zd.M p γ.lam, (tLoc Zd p γ).f, locF' Zd p F', (tLoc Zd p γ).T, (tLoc Zd p γ).T'⟩ :
      Loc.Term (Vp D p) (Zd.M p) D.R.rS) = chg t₂ (comb (Cm Zd p ξ) t₂.f') := by
    show _ = (⟨_, _, comb (Cm Zd p ξ) t₂.f', _, _⟩ : Loc.Term (Vp D p) (Zd.M p) D.R.rS)
    rw [ht₂, locTerm_f'_eq, comb_comb, hii, comb_one]
    rfl
  rw [e]
  refine gen_change (locH Zd p) t₂ (Cm Zd p ξ) (Cm Zd p ξ⁻¹) hC0 hC1 hCO hCiO hii' hii (fun g hg => ?_) hgen
  rw [← e]
  exact admissible_local_partner Zd p F0 γ.lam F' hR hA1 g hg
end Formalism.L2.SG.Pf.FrameGlobalPatching.FStar
