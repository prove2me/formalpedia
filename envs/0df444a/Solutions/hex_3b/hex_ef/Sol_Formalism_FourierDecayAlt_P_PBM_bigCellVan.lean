-- Prove2me | solution 1 for Formalism.FourierDecayAlt.P.PBM.bigCellVan
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-03T08:11:00.47042+00:00
-- url     : https://prove2.me/submissions/fdc3b84d-9f89-4413-ac81-db9cf20e6d8d

import Definitions.hex_11.hex_60.Def_Formalism_HermitianCurvature_StatementKB
import Definitions.hex_eb.hex_41.Def_Formalism_HermitianCurvature_RealInputsClosedAdmissibleSettings
import Definitions.hex_c4.hex_5b.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_DensityConstantOfParts
import Definitions.hex_f4.hex_38.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_UnipotentCoordinatesMeasurePreserving
import Definitions.hex_68.hex_57.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_ComponentFamilySettingOfSetting
import Definitions.hex_2d.hex_aa.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_AdjointnessPolynomiallyBounded
import Definitions.hex_43.hex_12.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WittOrthonormalBasis
import Definitions.hex_86.hex_89.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_BigCellHermitian
import Definitions.hex_ff.hex_13.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_TwoByOneBlock
import Definitions.hex_bd.hex_2e.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_NFRadRedA
import Definitions.hex_3f.hex_4c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_WCellMemOmPlus
import Definitions.hex_5e.hex_fa.Def_Formalism_FormalDegreeBessel_FinalBF
import Definitions.hex_0e.hex_28.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_VectorVanishesBigCell
import Theorems.hex_03.hex_bb.Thm_Formalism_FourierDecayAlt_P_PBM_ptPerm_bigPt
import Theorems.hex_4e.hex_d4.Thm_Formalism_FourierDecayAlt_P_PBM_cast_perm_eq_one
import Theorems.hex_7d.hex_b0.Thm_Formalism_FourierDecayAlt_P_PBM_zeta_big
import Theorems.hex_01.hex_5a.Thm_Formalism_FourierDecayAlt_P_PBM_zhat_bigCell_pt
import Theorems.hex_11.hex_01.Thm_Formalism_FourierDecayAlt_P_PBM_orbJ_one_zero
import Theorems.hex_d0.hex_fa.Thm_Formalism_FourierDecayAlt_P_PBM_jf_bigCell_zero
import Theorems.hex_a9.hex_f5.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_orbJ_pt
import Theorems.hex_34.hex_84.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_stabilizer_decomp_unitary_mul_unipotent
import Theorems.hex_25.hex_b4.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_std_vector_z
import Theorems.hex_2c.hex_ca.Thm_Formalism_FourierDecayAlt_P_Dx2_VV_std_vector_z_prime
import Theorems.hex_b7.hex_49.Thm_Formalism_FourierDecayAlt_P_LeftDerivativeCurves_Comm_symm
import Theorems.hex_f4.hex_f5.Thm_Formalism_FourierDecayAlt_P_Qx2_Good_map_zero
import Theorems.hex_08.hex_46.Thm_Formalism_FourierDecayAlt_P_Qx2_PolyFam_at
import Theorems.hex_76.hex_4d.Thm_Formalism_FourierDecayAlt_P_Qx8_IsLin_map_zero
import Theorems.hex_8c.hex_ef.Thm_Formalism_FourierDecayAlt_P_TwoByOneBlock_trans
import Theorems.hex_83.hex_9e.Thm_Formalism_FourierDecayAlt_P_WeakDominationMajorants_NInt_base
import Theorems.hex_f8.hex_b8.Thm_Formalism_FourierDecayAlt_P_fibre_orbit_description
import Theorems.hex_8f.hex_b5.Thm_Formalism_FourierDecayAlt_P_ptG_spec
import Theorems.hex_b3.hex_27.Thm_Formalism_QuantumDeterminants_bigCellMem
import Theorems.hex_5e.hex_cf.Thm_P2M_Formalism_FourierDecayAlt_P_Dx2_VV_ptMatN_monoP__b18c13a6c4a0


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Formalism.REAL Formalism.QuantumDeterminants Formalism.FourierDecayAlt
noncomputable section
open Formalism Formalism.FourierDecayAlt Formalism.FourierDecayAlt.P Formalism.FourierDecayAlt.P.PBM
open Formalism.FourierDecayAlt.P.PBJ
namespace Formalism.FourierDecayAlt.P.PBM
theorem _root_.solution : PBJ.BigCellVan := by
  intro Wp Wq _ _ _ _ _ _ P p F _ hR d hd
  show D.vecV p.T.base p.ν' p.m₀ F (bigPt d) = 0
  unfold D.vecV
  split_ifs with h h'
  · obtain ⟨hγ, hZγ, -⟩ := h'.choose_spec
    have hζ : Tz P.k P.r p.T.base.z * Tz P.k P.r p.T.base.z' < Complex.normSq (d (Fin.last P.r)) :=
      zeta_big _ d h.2
    have hc : ∀ a : Fin P.r, d a.castSucc ≠ 0 := fun a => hd _
    have hsec := p.T.base.sec.2 _ hζ
    have hγ' : bigCell P.k P.r (fun i => d i.castSucc) (p.T.base.μsec (d (Fin.last P.r))) ∈ B.GV P.k P.r :=
      bigCellMem P.k P.r _ _ hc hsec.1
    have hZγ' := zhat_bigCell_pt p.T.base d hζ
    have hpos : 0 < Gf P.k P.r p.T.base.z p.T.base.z' h'.choose := by
      rw [← Formalism.FourierDecayAlt.P.ptG_spec P.k P.r _ _ (bigPt d) _ h.1 hZγ]; exact h.2
    have hpos' : 0 < Gf P.k P.r p.T.base.z p.T.base.z'
        (bigCell P.k P.r (fun i => d i.castSucc) (p.T.base.μsec (d (Fin.last P.r)))) := by
      rw [← Formalism.FourierDecayAlt.P.ptG_spec P.k P.r _ _ (bigPt d) _ h.1 hZγ']; exact h.2
    obtain ⟨s, hs, s', hs', hγs⟩ := Formalism.FourierDecayAlt.P.fibre_orbit_description P.k P.r p.T.base.z p.T.base.z'
      ⟨p.T.base.k_pos, Formalism.FourierDecayAlt.P.Dx2.VV.std_vector_z p.T.base, Formalism.FourierDecayAlt.P.Dx2.VV.std_vector_z_prime p.T.base⟩
      _ hγ _ hγ' hpos (hZγ.trans hZγ'.symm)
    obtain ⟨hA, hhA, nA, hnA, hfA, rfl⟩ := Formalism.FourierDecayAlt.P.Dx2.VV.stabilizer_decomp_unitary_mul_unipotent (Formalism.FourierDecayAlt.P.Dx2.VV.std_vector_z p.T.base) hs
    obtain ⟨hB, hhB, nB, hnB, hfB, rfl⟩ := Formalism.FourierDecayAlt.P.Dx2.VV.stabilizer_decomp_unitary_mul_unipotent (Formalism.FourierDecayAlt.P.Dx2.VV.std_vector_z_prime p.T.base) hs'
    have hlaw := Formalism.FourierDecayAlt.P.Dx2.VV.orbJ_pt p.T.base (bigPt d) h.1 hγ hZγ hpos hhA hnA hfA hhB hnB hfB F
    rw [← hγs] at hlaw
    rw [← hlaw]
    have hw : (h.1.2 ▸ D.ptPerm (bigPt d) : Equiv.Perm (Fin (P.r + 1))) = 1 :=
      cast_perm_eq_one _ _ (ptPerm_bigPt d hd)
    obtain ⟨hmono, hnz⟩ := Formalism.FourierDecayAlt.P.Dx2.VV.ptMatN_monoP' (bigPt d) (P.r + 1) h.1.2 h.1.1
    rw [hw] at hmono
    rw [hw, orbJ_one_zero p.T.base hγ' hpos' hnz (hZγ'.trans hmono) F
      (jf_bigCell_zero P p.T.base F hR _ hc _ hζ), map_zero]
  · rfl
  · rfl
end Formalism.FourierDecayAlt.P.PBM
