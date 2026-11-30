-- Prove2me | solution 1 for GlobalTheory.DegVol.TopLayer.isBlock_of_frame
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T00:36:56.652273+00:00
-- url     : https://prove2.me/submissions/03692061-1cd4-408b-b523-5f323f1209a5

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NormalFormFlagLatticesNearUnderStabiliser
import Definitions.hex_d1.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoordOfMemXa
import Definitions.hex_a0.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsBlockOfFrame
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_12.hex_e7.Thm_GlobalTheory_DegVol_RealMat_herm_eI
import Theorems.hex_66.hex_d9.Thm_GlobalTheory_DegVol_RealMat_herm_mulVec
import Theorems.hex_4f.hex_0c.Thm_GlobalTheory_DegVol_RealMat_herm_smul_left
import Theorems.hex_13.hex_5e.Thm_GlobalTheory_DegVol_RealMat_herm_smul_right
import Theorems.hex_17.hex_5b.Thm_Reformulated_AutPerF_AinfInv_liftFracWitt_algebraMap
import Theorems.hex_6e.hex_fa.Thm_Reformulated_AutPerF_Ainf_ofWitt_teichmuller
import Theorems.hex_cd.hex_fd.Thm_Reformulated_AutPerF_Ainf_theta_xi
import Theorems.hex_a8.hex_6a.Thm_Reformulated_AutPerF_Bcris_logTeich_one
import Theorems.hex_b8.hex_3c.Thm_Reformulated_AutPerF_BdRPlus_mapEquiv_apply
import Theorems.hex_ec.hex_21.Thm_Reformulated_AutPerF_BdRPlus_thetaC_wittSection
import Theorems.hex_c9.hex_36.Thm_Reformulated_AutPerF_BdR_map_algebraMap
import Theorems.hex_24.hex_3f.Thm_Reformulated_AutPerF_BdR_map_algebraMap_padic
import Theorems.hex_66.hex_ea.Thm_Reformulated_AutPerF_BdR_map_refl
import Theorems.hex_54.hex_a7.Thm_Reformulated_AutPerF_Bst_frob_algebraMap
import Theorems.hex_4b.hex_33.Thm_Reformulated_AutPerF_Bst_frob_algebraMap_padic
import Theorems.hex_a9.hex_03.Thm_Reformulated_AutPerF_Bst_frob_logFlat
import Theorems.hex_b9.hex_38.Thm_Reformulated_AutPerF_Bst_map_algebraMap
import Theorems.hex_b2.hex_9e.Thm_Reformulated_AutPerF_Bst_map_algebraMap_padic
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
import Theorems.hex_00.hex_38.Thm_Reformulated_AutPerF_Bst_map_logFlat
import Theorems.hex_51.hex_36.Thm_Reformulated_AutPerF_Bst_monodromy_algebraMap
import Theorems.hex_32.hex_c0.Thm_Reformulated_AutPerF_Bst_monodromy_logFlat
import Theorems.hex_2e.hex_0c.Thm_Reformulated_AutPerF_OCK_coe_ofInteger
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_b5.hex_a0.Thm_Reformulated_AutPerF_thetaC_padicAlgClToBdRPlus
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.FrobeniusOrbits.galEquiv_apply
attribute [local simp] Formalism.GaloisCohomology.scalRep_apply
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Reformulated.AutPerF.Ainf.ofWitt_teichmuller
attribute [local simp] Reformulated.AutPerF.Ainf.theta_xi
attribute [local simp] Reformulated.AutPerF.AinfInv.liftFracWitt_algebraMap
attribute [local simp] Reformulated.AutPerF.Bcris.logTeich_one
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap
attribute [local simp] Reformulated.AutPerF.BdR.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.BdR.map_refl
attribute [local simp] Reformulated.AutPerF.BdRPlus.mapEquiv_apply
attribute [local simp] Reformulated.AutPerF.BdRPlus.thetaC_wittSection
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.frob_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.frob_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.map_algebraMap_padic
attribute [local simp] Reformulated.AutPerF.Bst.map_id
attribute [local simp] Reformulated.AutPerF.Bst.map_logFlat
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_algebraMap
attribute [local simp] Reformulated.AutPerF.Bst.monodromy_logFlat
attribute [local simp] Reformulated.AutPerF.OCK.coe_ofInteger
attribute [local simp] Reformulated.AutPerF.awayMap_algebraMap
attribute [local simp] Reformulated.AutPerF.fracWittLift_algebraMap
attribute [local simp] Reformulated.AutPerF.thetaC_padicAlgClToBdRPlus



set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegVol GlobalTheory.DegVol.TopLayer
open Formalism.HermitianLatticeCounting.P GlobalTheory.DegCnt.NFGeom GlobalTheory.DegCnt.PosJ
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  {H : HermSpace K V} {r : ℕ} (N : NF H r)
namespace GlobalTheory.DegVol.TopLayer
theorem _root_.solution [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {k : ℕ} {σ : K →+* ℂ} {ρ : ℝ} (hρ : ρ ≠ 0)
    {β : Fin r → ℕ} {Φ : V → Fin (2 * r + k + 1) → ℂ} {z z' : Fin (2 * r + k + 1) → ℂ} {g : Mat k r}
    (h : IsFrameOf N k σ ρ β Φ z z' g) : IsBlock N β := by
  obtain ⟨hreal, -, -, -, ⟨c0, hn⟩, hframe, -, -, -⟩ := h
  obtain ⟨hgG, -, -, hmono, hblk, -, -, hanti⟩ := hn
  have hZ : ∀ a b : Fin r, pr N a b ≠ 0 → Zr k r g b a ≠ 0 := by
    intro a b hab
    have hs : σ (H.B (N.F.e a.castSucc) (N.F'.e b.castSucc)) =
        (((ρ ^ (r - a.val) : ℝ) : ℂ) * star (((ρ ^ (r - b.val) : ℝ) : ℂ))) * Zr k r g b a := by
      rw [← hreal.2.2.1]
      have hu : gᴴ * Hpk k r * g = Hpk k r := hgG
      rw [← hu, ← RealMat.herm_mulVec, (hframe a).1, (hframe b).2, Matrix.mulVec_smul,
        RealMat.herm_smul_left, RealMat.herm_smul_right, RealMat.herm_eI]
      have hcol : (g *ᵥ bvec (eI k r a)) (esI k r b) = g (esI k r b) (eI k r a) := by
        simp [bvec, Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hcol]
      simp only [Zr]
      ring
    have h1 : σ (H.B (N.F.e a.castSucc) (N.F'.e b.castSucc)) ≠ 0 := (map_ne_zero σ).2 hab
    rw [hs] at h1
    exact right_ne_zero_of_mul h1
  have hcast : ∀ (x : Fin r) (hx : x.val < N.j), Fin.castLE N.j_le (⟨x.val, hx⟩ : Fin N.j) = x :=
    fun x hx => Fin.ext rfl
  refine ⟨hmono, hblk, fun a b hab => ?_, fun a b a' b' h1 h2 hbb => ?_⟩
  · obtain ⟨ha, hb⟩ := pr_lt N hab
    have hz : (Zr k r g).submatrix (Fin.castLE N.j_le) (Fin.castLE N.j_le) ⟨b.val, hb⟩ ⟨a.val, ha⟩ ≠ 0 := by
      rw [Matrix.submatrix_apply, hcast, hcast]
      exact hZ a b hab
    have e := hanti.2.2.1 _ _ hz
    simp only [hcast] at e
    exact e.symm
  · obtain ⟨ha1, hb1⟩ := pr_lt N h1
    obtain ⟨ha2, hb2⟩ := pr_lt N h2
    have hz1 : (Zr k r g).submatrix (Fin.castLE N.j_le) (Fin.castLE N.j_le) ⟨b.val, hb1⟩ ⟨a.val, ha1⟩ ≠ 0 := by
      rw [Matrix.submatrix_apply, hcast, hcast]
      exact hZ a b h1
    have hz2 : (Zr k r g).submatrix (Fin.castLE N.j_le) (Fin.castLE N.j_le) ⟨b'.val, hb2⟩ ⟨a'.val, ha2⟩ ≠ 0 := by
      rw [Matrix.submatrix_apply, hcast, hcast]
      exact hZ a' b' h2
    have hbb' : (fun x : Fin N.j => β (Fin.castLE N.j_le x)) ⟨b.val, hb1⟩ =
        (fun x : Fin N.j => β (Fin.castLE N.j_le x)) ⟨b'.val, hb2⟩ := by
      simp only [hcast]
      exact hbb
    obtain ⟨-, e1, e2⟩ := hanti.2.2.2 _ _ _ _ hz1 hz2 hbb'
    refine ⟨fun hb => ?_, fun hb => ?_⟩
    · have := e1 (by subst hb; rfl)
      exact Fin.ext (Fin.mk.inj_iff.mp this)
    · have := e2 (Fin.mk_lt_mk.mpr (Fin.lt_def.mp hb))
      exact Fin.lt_def.mpr (Fin.mk_lt_mk.mp this)
end GlobalTheory.DegVol.TopLayer
