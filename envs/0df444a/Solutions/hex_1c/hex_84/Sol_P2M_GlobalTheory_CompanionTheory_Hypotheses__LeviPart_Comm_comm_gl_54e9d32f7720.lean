-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_comm_gl_54e9d32f7720
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T21:04:36.761438+00:00
-- url     : https://prove2.me/submissions/b41d4519-8f4f-46b7-b46b-722086dcc338

import Mathlib
import Definitions.hex_9d.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_FiniteDimensionalOfSlices
import Definitions.hex_f0.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GlobalProofs_LeviEqISupParts
import Theorems.hex_92.hex_68.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_commute_of_proj_d06d098e2c6f
import Theorems.hex_1d.hex_27.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_mul_eq_of_unitary_1ceace18c49f
import Theorems.hex_ca.hex_4d.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_sub_68e9bc9ec254
import Theorems.hex_05.hex_20.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_blockDiag_cancel_7ebe600023ff
import Theorems.hex_f4.hex_d8.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_xJ_frameProj_020f1d7b0a0f
import Theorems.hex_a3.hex_2f.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_yJ_frameProj_1fca84ee4e3d
import Theorems.hex_bc.hex_fe.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_frameProj_selfAdj_e0b22aa43529
import Theorems.hex_fb.hex_06.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_cT_map_c1a6b63cea7b
import Theorems.hex_7d.hex_17.Thm_P2M_GlobalTheory_CompanionTheory_Hypotheses__LeviPart_Comm_fix_of_perp_0bd920ffb326
import Theorems.hex_89.hex_86.Thm_Formalism_L2_Col_sub_mul
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_11.hex_ac.Thm_Formalism_UG_P_cT_map
import Theorems.hex_5f.hex_f0.Thm_GlobalTheory_AdelicU_matHom_injective
import Theorems.hex_2f.hex_1a.Thm_GlobalTheory_CoverDS_UnitEquiv_symm
import Theorems.hex_95.hex_22.Thm_GlobalTheory_CoverDS_UnitEquiv_trans
import Theorems.hex_b6.hex_b7.Thm_GlobalTheory_IwahoriInj_Inj_trans
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_eb.hex_1e.Thm_GlobalTheory_LeviIso_IsFrame_ext
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_29.hex_ca.Thm_GlobalTheory_LocalQuad_HermClass_Congr_symm
import Theorems.hex_60.hex_54.Thm_GlobalTheory_LocalQuad_HermClass_Congr_trans
import Theorems.hex_4a.hex_a4.Thm_GlobalTheory_Mem_CovolTransport_cT_map
import Theorems.hex_cf.hex_a1.Thm_GlobalTheory_Mem_InfGroup_cT_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_70.hex_2c.Thm_GlobalTheory_QuadSymbol_NormBaseChange_NormsEscape_trans
import Theorems.hex_48.hex_68.Thm_GlobalTheory_QuadSymbol_NormIndex_Nm_symm
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans
import Theorems.hex_27.hex_5c.Thm_GlobalTheory_SmGL_Segment_Linked_symm
import Theorems.hex_5b.hex_67.Thm_GlobalTheory_UnitaryGlue_cT_map
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Published GlobalTheory.Published.AutFin GlobalTheory.StdPar GlobalTheory.ThK.SmoothLev GlobalTheory.CompanionTheory.Hypotheses₂.ConstFin GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart
open GlobalTheory.UAut GlobalTheory.AdelicU GlobalTheory.SiegelSet
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Hypotheses₂ GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
  {σ : E →ₐ[F] E} {n : ℕ} {J : Matrix (Fin n) (Fin n) E} {r : ℕ} {X Y : Matrix (Fin n) (Fin r) E}
namespace GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
theorem _root_.solution (hCM : IsCMExt F E σ) (hJ : IsHermND σ J) (hW : IsWittFrame σ J X Y) {T : Finset (Fin r)} {k : Fin r}
    {x y : GAd σ J} (hx : x ∈ glPart σ J X Y T k)
    (hy : (GlobalTheory.AdelicU.matHom (AF F) σ J y).1 * (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F)) =
      (frameProj σ J X Y (block T k)).map (inclR (F := F) (AF F))) : Commute x y := by
  set P := frameProj σ J X Y (block T k)
  set P' := P.map (inclR (F := F) (AF F))
  set gx := (GlobalTheory.AdelicU.matHom (AF F) σ J x).1
  set gy := (GlobalTheory.AdelicU.matHom (AF F) σ J y).1
  have hgx : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) gx * JR (F := F) (AF F) J * gx = JR (F := F) (AF F) J :=
    (show HR (AF F) σ J from x).2
  have hgy : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) gy * JR (F := F) (AF F) J * gy = JR (F := F) (AF F) J :=
    (show HR (AF F) σ J from y).2
  have hJR : JR (F := F) (AF F) J = J.map (inclR (F := F) (AF F)) := rfl
  have hJu : IsUnit (JR (F := F) (AF F) J).det := by
    rw [hJR, show (J.map (inclR (F := F) (E := E) (AF F))).det = inclR (F := F) (E := E) (AF F) J.det from
      (RingHom.map_det (inclR (F := F) (E := E) (AF F)) J).symm]
    exact (isUnit_iff_ne_zero.2 hJ.2).map (inclR (F := F) (E := E) (AF F))
  have hPs : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) P' * JR (F := F) (AF F) J = JR (F := F) (AF F) J * P' := by
    rw [cT_map, hJR, ← Matrix.map_mul, ← Matrix.map_mul, frameProj_selfAdj hCM hJ]
  have hQs : Formalism.UG.cT (Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes.sigR (AF F) σ) (1 - P') * JR (F := F) (AF F) J = JR (F := F) (AF F) J * (1 - P') := by
    rw [GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm.cT_sub, Formalism.UG.cT_one, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul,
      Matrix.mul_one, hPs]
  have hQ : 1 - P' = (1 - P).map (inclR (F := F) (AF F)) := by
    rw [Matrix.map_sub _ (map_sub (inclR (F := F) (E := E) (AF F))), Matrix.map_one _ (map_zero _) (map_one _)]
  have hxQ : gx * (1 - P') = 1 - P' := by
    rw [hQ]
    refine fix_of_perp (Subgroup.mem_inf.1 hx).2 (1 - P) ?_ ?_
    · rw [Matrix.mul_sub, Matrix.mul_one, xJ_frameProj hW]
      exact blockDiag_cancel _
    · rw [Matrix.mul_sub, Matrix.mul_one, yJ_frameProj hCM hJ hW]
      exact blockDiag_cancel _
  have hQx : (1 - P') * gx = 1 - P' := mul_eq_of_unitary hJu hgx hQs hxQ
  have hxP : gx * P' = P' * gx := by
    have := hxQ.trans hQx.symm
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul] at this
    exact sub_right_injective this
  have hyP' : P' * gy = P' := mul_eq_of_unitary hJu hgy hPs hy
  have hyQ : gy * (1 - P') = (1 - P') * gy := by
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.one_mul, hy, hyP']
  have hc : gx * gy = gy * gx := commute_of_proj (add_sub_cancel P' 1) hxP hxQ hy hyQ
  refine GlobalTheory.AdelicU.matHom_injective (AF F) σ J ?_
  rw [map_mul, map_mul]
  exact Units.ext (by rw [Units.val_mul, Units.val_mul]; exact hc)
end GlobalTheory.CompanionTheory.Hypotheses₂.LeviPart.Comm
