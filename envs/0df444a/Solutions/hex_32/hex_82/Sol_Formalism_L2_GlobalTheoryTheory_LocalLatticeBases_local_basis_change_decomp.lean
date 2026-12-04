-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.local_basis_change_decomp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T16:24:46.179627+00:00
-- url     : https://prove2.me/submissions/7b6a8efc-b5c3-4354-8711-453eb228aa8a

import Definitions.hex_17.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_WeylLengthDiagonalUnitUniformiser
import Definitions.hex_44.hex_4c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwDecomp
import Definitions.hex_62.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_ValuationDetBasisChange
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_e8.hex_ba.Def_Formalism_SharpRestriction_GlobalSchurBounds_FiniteModelOfAdmissibleTransports
import Definitions.hex_ec.hex_6c.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LinearIndependentProdRenameOfCard
import Definitions.hex_db.hex_37.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LocalBasisChangeDecompCompatible
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_10.hex_0d.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwA_T_smul_Ld_mem_Lk
import Theorems.hex_cc.hex_f0.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_col_loc
import Theorems.hex_9f.hex_65.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_decomp
import Theorems.hex_40.hex_fc.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_locBasis_int
import Theorems.hex_98.hex_a1.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_loc_Ow
import Theorems.hex_f3.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_mem_Ow
import Theorems.hex_48.hex_ea.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_bwD_mulVec_col
import Theorems.hex_58.hex_a0.Thm_Formalism_MainNotions_G_HEv_ne_zero
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_6f.hex_1c.Thm_Formalism_MainNotions_product_first_zeroth_parts_exists_unif
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem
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
import Theorems.hex_87.hex_ea.Thm_Reformulated_AutPerF_PFlat_coe_smul
import Theorems.hex_c4.hex_d8.Thm_Reformulated_AutPerF_awayMap_algebraMap
import Theorems.hex_31.hex_43.Thm_Reformulated_AutPerF_fracWittLift_algebraMap
import Theorems.hex_e3.hex_90.Thm_Reformulated_AutPerF_tateModule_coe_smul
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open MvPolynomial
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
open scoped Matrix
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution (A : AtTTied u) (w : D.what₂.places.Pl) (hw : OverT D u w) (v : (D.mem u).A.vT)
    (i : ℕ) (hi : i ≤ D.R.m) (Lv : LvTied u A i hi) (c : (D.mem u).C.cls i)
    (hLc0 : clsCrd D u i hi c ≤ Ld D u i hi c) (B B' : GL (Fin (D.R.N i)) D.host.E)
    (hB : IsLocBasis (D.mem u).A.T (Ld D u i hi c : Set _) B)
    (hB' : IsLocBasis (D.mem u).A.T (Lk A i hi v c : Set _) B')
    (hunit : ((((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).map
        (embT D ((D.fm u).tauOf w v))).det * (((D.mem u).A.T : ℂ))⁻¹ ∈ bwA_Ow D w ∧
      ((D.mem u).A.T : ℂ) * (((((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).map
        (embT D ((D.fm u).tauOf w v))).det)⁻¹ ∈ bwA_Ow D w) :
    ∃ (K₁ K₂ : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) ℂ) (j : Fin (D.R.N i)) (ϖ : bwA_Ow D w)
      (ε η : (bwA_Ow D w)ˣ), Irreducible ϖ ∧
      K₁ ∈ bwA_EO (bwA_Ow D w) (D.R.N i) ∧ K₂ ∈ bwA_EO (bwA_Ow D w) (D.R.N i) ∧ K₁.det * K₂.det = 1 ∧
      ((D.mem u).A.T : ℂ) = ((η : bwA_Ow D w) : ℂ) *
        (((ε : bwA_Ow D w) * ϖ ^ D.what₂.places.ramIdx w : bwA_Ow D w) : ℂ) ∧
      bwA_N D ((D.fm u).tauOf w v) B B' ((D.fm u).tauOf w v) =
        K₁ * Matrix.diagonal (Function.update 1 j
          ((((ε : bwA_Ow D w) * ϖ ^ D.what₂.places.ramIdx w : bwA_Ow D w) : ℂ))⁻¹) * K₂ := by
  have hLk : Lk A i hi v c ≤ Ld D u i hi c := sup_le hLc0 Submodule.smul_le_right
  have hNe : bwA_N D ((D.fm u).tauOf w v) B B' ((D.fm u).tauOf w v) =
      (((B'⁻¹ * B : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).map
        (embT D ((D.fm u).tauOf w v)) := by
    simp only [bwA_N, atInf, ↓reduceIte]
  rw [hNe]
  set σ := embT D ((D.fm u).tauOf w v) with hσ
  set N := (((B'⁻¹ * B : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).map σ
    with hNdef
  set M := (((B⁻¹ * B' : GL (Fin (D.R.N i)) D.host.E) : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E)).map σ
    with hMdef
  set colB : Fin (D.R.N i) → Fin (D.R.N i) → D.host.E :=
    fun k r => (B : Matrix (Fin (D.R.N i)) (Fin (D.R.N i)) D.host.E) r k with hcolB
  have hNa : ∀ a k, N a k = σ ((((B'⁻¹ : GL (Fin (D.R.N i)) D.host.E) : Matrix _ _ D.host.E) *ᵥ colB k) a) := by
    intro a k; rw [hcolB, bwD_mulVec_col, ← Units.val_mul]; rfl
  have hNM : N * M = 1 := by
    rw [hNdef, hMdef, ← Matrix.map_mul, ← Units.val_mul,
      show B'⁻¹ * B * (B⁻¹ * B') = 1 by group, Units.val_one, Matrix.map_one _ (map_zero σ) (map_one σ)]
  have hMI : bwD_Int (bwA_Ow D w) M := by
    intro a k
    obtain ⟨s, hs, hsL⟩ := bwD_col_loc D u w hw hB' k
    have := bwD_locBasis_int D u w hw ((D.fm u).tauOf w v) hB _ s hs (hLk hsL) a
    rw [bwD_mulVec_col, ← Units.val_mul] at this
    exact this
  choose sB hsB hsBL using fun k => bwD_col_loc D u w hw hB k
  have hT0 : ∀ k, (sB k : D.host.E) ≠ 0 := fun k => Nat.cast_ne_zero.2 (fun h => hsB k (h ▸ dvd_zero _))
  have htN : ∀ a b, ((D.mem u).A.T : ℂ) * N a b ∈ bwA_Ow D w := by
    intro a b
    have hL : (sB b : D.host.E) • (((D.mem u).A.T : D.host.E) • colB b) ∈ (Lk A i hi v c : Set _) := by
      rw [smul_comm]
      have := bwA_T_smul_Ld_mem_Lk D u A i hi v c _ (hsBL b)
      rw [Nat.cast_smul_eq_nsmul, ← Nat.cast_smul_eq_nsmul D.host.E] at this
      exact this
    have := bwD_locBasis_int D u w hw ((D.fm u).tauOf w v) hB' _ (sB b) (hsB b) hL a
    rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul, map_mul, map_natCast] at this
    rw [hNa]; exact this
  obtain ⟨j, av, hav, hcol⟩ : ∃ (j : Fin (D.R.N i)) (av : Fin (D.R.N i) → ℂ), (∀ k, av k ∈ bwA_Ow D w) ∧
      ∀ k, k ≠ j → ∀ a, N a k - N a j * av k ∈ bwA_Ow D w := by
    set φ : Fin (D.R.N i) → (D.mem u).A.Fv v := fun k => (D.fm u).fv i v c (Lv.pr v c ⟨_, hsBL k⟩) with hφ
    by_cases hex : ∃ j, φ j ≠ 0
    · obtain ⟨j, hj⟩ := hex
      choose α hα using fun k => A.res_surj v (φ k / φ j)
      refine ⟨j, fun k => σ ((α k : D.host.E) * (sB j : D.host.E) / (sB k : D.host.E)), fun k => ?_, fun k _ a => ?_⟩
      · refine bwD_mem_Ow D u w hw _ _ (sB k) (hsB k) ⟨α k * (sB j : 𝓞 D.host.E), ?_⟩
        rw [map_mul, map_natCast]; field_simp [hT0 k]
      · set q : D.host.E := (α k : D.host.E) * (sB j : D.host.E) / (sB k : D.host.E) with hq
        have hz : (D.fm u).fv i v c (Lv.pr v c (⟨_, hsBL k⟩ - α k • ⟨_, hsBL j⟩)) = 0 := by
          rw [map_sub, map_sub, Lv.pr_smul, map_smul, hα k, smul_eq_mul, div_mul_cancel₀ _ hj, sub_self]
        have hzL := (Lv.fv_ker v c _).1 hz
        have hx : (sB k : D.host.E) • (colB k - q • colB j) ∈ (Lk A i hi v c : Set _) := by
          have e : (sB k : D.host.E) • (colB k - q • colB j) =
              ((⟨_, hsBL k⟩ - α k • ⟨_, hsBL j⟩ : Ld D u i hi c) : Fin (D.R.N i) → D.host.E) := by
            ext r
            simp only [Submodule.coe_sub, Submodule.coe_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hq]
            rw [Algebra.smul_def]
            field_simp [hT0 k]
            ring
          rw [e]; exact hzL
        have := bwD_locBasis_int D u w hw ((D.fm u).tauOf w v) hB' _ (sB k) (hsB k) hx a
        rw [Matrix.mulVec_sub, Matrix.mulVec_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, map_sub, map_mul] at this
        rw [hNa, hNa, mul_comm (σ _)]; exact this
    · push Not at hex
      refine ⟨⟨0, D.R.N_pos i⟩, 0, fun _ => (bwA_Ow D w).zero_mem, fun k _ a => ?_⟩
      rw [Pi.zero_apply, mul_zero, sub_zero, hNa]
      exact bwD_locBasis_int D u w hw ((D.fm u).tauOf w v) hB' _ (sB k) (hsB k)
        ((Lv.fv_ker v c _).1 (hex k)) a
  obtain ⟨K₁, K₂, hK₁, hK₂, hpO, hp0, hdet, -, hdec⟩ :=
    bwD_decomp (bwD_loc_Ow D w) N M _ hMI hNM htN j av hav hcol

  have hKK : K₁.det * K₂.det = 1 := by
    have h1 := congrArg Matrix.det hdec
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal,
      Finset.prod_update_of_mem (Finset.mem_univ j)] at h1
    simp only [Pi.one_apply, Finset.prod_const_one, mul_one] at h1
    rw [h1] at hdet
    have : K₁.det * M.det⁻¹ * K₂.det * M.det = K₁.det * K₂.det := by field_simp
    rw [← this]; exact hdet

  obtain ⟨ϖ₀, hϖ₀, ε₀, hT⟩ := Formalism.MainNotions.product_first_zeroth_parts.exists_unif (D := D) (u := u) w hw
  let e : intW D.what₂.places w ≃+* bwA_Ow D w :=
    (intW D.what₂.places w).equivMapOfInjective D.what₂.embLL D.what₂.embLL.injective
  have hTne : ((D.mem u).A.T : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (D.mem u).A.T_prime.ne_zero
  obtain ⟨h1, h2⟩ := hunit
  let uu : (bwA_Ow D w)ˣ :=
    { val := ⟨M.det * ((D.mem u).A.T : ℂ)⁻¹, h1⟩
      inv := ⟨((D.mem u).A.T : ℂ) * M.det⁻¹, h2⟩
      val_inv := by apply Subtype.ext; show M.det * ((D.mem u).A.T : ℂ)⁻¹ * (((D.mem u).A.T : ℂ) * M.det⁻¹) = 1
                    field_simp
      inv_val := by apply Subtype.ext; show ((D.mem u).A.T : ℂ) * M.det⁻¹ * (M.det * ((D.mem u).A.T : ℂ)⁻¹) = 1
                    field_simp }
  have hTe : ((D.mem u).A.T : ℂ) = (((Units.map (e : intW D.what₂.places w →* bwA_Ow D w) ε₀ : bwA_Ow D w) *
      (e ϖ₀) ^ D.what₂.places.ramIdx w : bwA_Ow D w) : ℂ) := by
    have h3 := congrArg (fun x => ((e x : bwA_Ow D w) : ℂ)) hT
    simp only [map_mul, map_pow, map_natCast] at h3
    rw [Units.coe_map]
    exact_mod_cast h3
  have hval : (((uu * Units.map (e : intW D.what₂.places w →* bwA_Ow D w) ε₀ : (bwA_Ow D w)ˣ) : bwA_Ow D w) *
      (e ϖ₀) ^ D.what₂.places.ramIdx w : bwA_Ow D w) = M.det := by
    rw [Units.val_mul, mul_assoc, Subring.coe_mul, ← hTe]
    show M.det * ((D.mem u).A.T : ℂ)⁻¹ * ((D.mem u).A.T : ℂ) = M.det
    field_simp
  refine ⟨K₁, K₂, j, e ϖ₀, uu * Units.map (e : intW D.what₂.places w →* bwA_Ow D w) ε₀, uu⁻¹,
    (MulEquiv.irreducible_iff e).2 hϖ₀, hK₁, hK₂, hKK, ?_, ?_⟩
  · rw [hval]
    show ((D.mem u).A.T : ℂ) = ((D.mem u).A.T : ℂ) * M.det⁻¹ * M.det
    field_simp
  · rw [hval]
    exact hdec
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
