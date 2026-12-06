-- Prove2me | solution 1 for Formalism.L2.SG.Pf.ZsVolShape.mem_stZSet_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T00:34:21.372558+00:00
-- url     : https://prove2.me/submissions/7d989bb0-2904-4197-9373-16aff565e238

import Definitions.hex_70.hex_9a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsUpUniMul
import Definitions.hex_9f.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPf
import Definitions.hex_49.hex_49.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_StabilizerIndexVolumes_VolumeIndexBStable
import Definitions.hex_b7.hex_da.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ZsVolShape
import Theorems.hex_99.hex_bc.Thm_Formalism_HermitianLatticeCounting_P_IntegralityLocalGlobal_locGlob
import Theorems.hex_e1.hex_2f.Thm_Formalism_L2_SG_Pf_LatDictZ_Z5_loc_iff
import Theorems.hex_58.hex_3f.Thm_Formalism_L2_SG_Pf_LatDict_loc_iff
import Theorems.hex_e5.hex_0c.Thm_Formalism_L2_SG_Pf_StabIntSh_glob_iff
import Theorems.hex_f9.hex_33.Thm_Formalism_L2_SG_Pf_StabIntSh_locGlob
import Theorems.hex_02.hex_07.Thm_Formalism_L2_SG_Pf_StabIntSh_locShapeG
import Theorems.hex_2c.hex_e2.Thm_Formalism_L2_SG_Pf_StabIntSh_locShapeL
import Theorems.hex_71.hex_99.Thm_Formalism_L2_SG_Pf_StabIntSh_loc_iff
import Theorems.hex_8c.hex_c9.Thm_Formalism_L2_SG_Pf_StabIntSh_shapeNZ
import Theorems.hex_0e.hex_81.Thm_Formalism_L2_SG_Pf_StabShape_move
import Theorems.hex_cb.hex_4c.Thm_Formalism_L2_SG_Pf_StabShape_uniq
import Theorems.hex_92.hex_04.Thm_Formalism_MainNotions_BridgeLemma_loc_iff
import Theorems.hex_fd.hex_bf.Thm_PI_UnitaryGroupMassFormula_AdIndexEq_QRG_move


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ZsVolShape
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermDef Formalism.L2.SG.PairVal
  Formalism.L2.SG.Pf.ZsVolCut Formalism.L2.SG.Pf.ZsVolGrp Matrix
open Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : Formalism.BasicNotions.D7} (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)
  (δ : ∀ p : PlF D, (D.s.atP p).Fp) (u u' : D.what₂.Word)
namespace Formalism.L2.SG.Pf.ZsVolShape
theorem _root_.solution (hA : ∀ p, Agree δ M p) (Z L : MatR D) (a : GLR D) :
    a ∈ stZSet M δ u u' Z L ↔ ∃ a' : GLR D, (a : MatR D) = L⁻¹ * (a' : MatR D) * L ∧ IsLoUni (a' : MatR D) ∧
      ∃ b : MatR D, IsUpUni b ∧ (a' : MatR D) * ZhatOM Z * b = ZhatOM Z ∧
        Formalism.L2.SG.Pf.StabIntSh.EntryShape D (a' : MatR D) b := by
  have hL := Formalism.L2.SG.Pf.StabIntSh.locShapeL (D := D)
  have hG := Formalism.L2.SG.Pf.StabIntSh.locShapeG (D := D)
  have hLG := Formalism.L2.SG.Pf.StabIntSh.locGlob (D := D)
  have hNZ := Formalism.L2.SG.Pf.StabIntSh.shapeNZ (D := D)
  constructor
  · rintro ⟨a', ha, hlo, b, hb, hZ, hp⟩
    refine ⟨a', ha, hlo, b, hb, hZ, (Formalism.L2.SG.Pf.StabIntSh.glob_iff hLG hNZ _ _).1 fun p => ?_⟩
    obtain ⟨l, ρ, hl, hρ, hm⟩ := hp p
    obtain ⟨e1, e2⟩ := Formalism.L2.SG.Pf.StabShape.uniq δ M u u' (hA p) _ _ hlo hb l ρ hl.1 hρ.1 hm
    rw [e1] at hl
    rw [e2] at hρ
    exact (Formalism.L2.SG.Pf.StabIntSh.loc_iff hL hG (p := p) hA hlo hb).1 ⟨hl, hρ⟩
  · rintro ⟨a', ha, hlo, b, hb, hZ, he⟩
    refine ⟨a', ha, hlo, b, hb, hZ, fun p => ?_⟩
    have h := (Formalism.L2.SG.Pf.StabIntSh.loc_iff hL hG (p := p) hA hlo hb).2
      ((Formalism.L2.SG.Pf.StabIntSh.glob_iff hLG hNZ _ _).2 he p)
    exact ⟨_, _, h.1, h.2, Formalism.L2.SG.Pf.StabShape.move δ M u u' (hA p) _ _ hlo hb⟩
end Formalism.L2.SG.Pf.ZsVolShape
