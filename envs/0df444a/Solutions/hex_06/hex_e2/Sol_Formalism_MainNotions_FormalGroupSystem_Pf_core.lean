-- Prove2me | solution 1 for Formalism.MainNotions.FormalGroupSystem.Pf.core
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T21:37:40.489145+00:00
-- url     : https://prove2.me/submissions/c6165ed0-231f-4b24-9eb5-567f806cffa2

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_3c.hex_60.Def_Formalism_SharpRestriction_GrowthBounds_LatticeSystems
import Definitions.hex_0c.hex_19.Def_Formalism_ThetaLogCoordinates_ProductIdealMonotone_ProductIdealProofs_ElementarySymmetricExpBound
import Definitions.hex_73.hex_be.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_StabilizerCount
import Theorems.hex_79.hex_13.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_prodIdeal_le
import Theorems.hex_eb.hex_d7.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_prodIdeal_shift
import Theorems.hex_e5.hex_de.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_m_finite
import Theorems.hex_53.hex_31.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_m_free
import Theorems.hex_d9.hex_1a.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_svc_p_ne_zero
import Theorems.hex_b0.hex_23.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_dna_le_d
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_09.hex_5d.Thm_Formalism_G0_ManyOrbitsP_allBut_mono
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3d.hex_c2.Thm_Formalism_InvariantFactorPaths_G0_inverse_shift
import Theorems.hex_7d.hex_ce.Thm_Formalism_MainNotions_G_LatticeSystems_allLE
import Theorems.hex_88.hex_05.Thm_Formalism_MainNotions_G_LatticeSystems_esymmOn_nonneg
import Theorems.hex_9b.hex_00.Thm_Formalism_MainNotions_G_LatticeSystems_esymm_clause
import Theorems.hex_6d.hex_c3.Thm_Formalism_MainNotions_G_LatticeSystems_inj_clause
import Theorems.hex_70.hex_a1.Thm_Formalism_MainNotions_G_LatticeSystems_lengthFromAllBut
import Theorems.hex_bd.hex_d5.Thm_Formalism_MainNotions_G_LatticeSystems_sat_clause
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_30.hex_1d.Thm_P2M_Formalism_MainNotions_G_LatticeSystems_kappa_nonneg__aa089eac1f2c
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
open scoped BigOperators Pointwise
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.MainNotions.SelectionLemmas Formalism.G0 Formalism.MainNotions.G.LatticeSystems
variable {p : ℕ}
namespace Formalism.MainNotions.FormalGroupSystem.Pf
theorem _root_.solution (D : Formalism.BasicNotions.D7) (G : GAtP p) (v0 : Fin G.P.nV) (e : ℕ)
    (hs1 : G.Mna.map (((p : G.O) ^ e) • LinearMap.id) ≤ G.M) (hs2 : G.M ≤ G.Mna)
    (h9 : Formalism.MainNotions.SelectionLemmas.Conclusion1 D G) (h12a : ∀ v, ∀ F ∈ G.Mna, G.yv v F ∈ G.Mna)
    (h12b : ∀ v, ∀ F ∈ G.M, G.yv v F ∈ G.M) (h13 : G.FinClasses)
    (VV : Finset (Fin G.P.nV)) (t Sv : Fin G.P.nV → ℕ) (Dd cStar S m : ℕ) (κ : Fin G.P.nV → ℝ)
    (V' : Submodule G.O G.Fn) (hm : 1 ≤ m) (hS : ∀ v ∈ VV, Sv v ≤ S)
    (hLP : ∀ v ∈ VV, LPprime (W := G.P.W v) (Qq := G.P.Qq v) (O := G.O) (Kf := G.Kf) p (G.P.n' v) (G.P.ι v)
      (G.P.σ v) G.P.w G.P.r (G.P.lam0 v) (t v) Dd (κ v) cStar)
    (hsat : Formalism.MainNotions.SelectionLemmas.IsSaturatedIn (G.M ⊓ V') G.M) (hSig : (m : ℝ) * ∑ v ∈ VV, κ v ≤ 1 / 2) :
    prodIdeal G VV m Sv G.M ⊓ (Ideal.span {(p : G.O) ^ (e + tau VV m Dd t)}) • G.M ⊓ V' ≤
        (Ideal.span {(p : G.O) ^ (e + tau VV m Dd t)}) • (G.M ⊓ V') ∧
    ∃ ℓ : ℕ, Module.length G.O (↥(G.M ⊓ V') ⧸ Submodule.comap (G.M ⊓ V').subtype
        (prodIdeal G VV m Sv G.M ⊓ (Ideal.span {(p : G.O) ^ (e + tau VV m Dd t)}) • G.M ⊓ V')) = ℓ ∧
      (ℓ : ℝ) ≤ ((Module.length G.O (G.O ⧸ Ideal.span {(p : G.O)})).toNat : ℝ) *
        ((G.d : ℝ) * (((e + tau VV m Dd t : ℕ) : ℝ) + 2 * S * ((m : ℝ) * ∑ v ∈ VV, κ v))) := by
  obtain ⟨⟨hthm, -⟩, -⟩ := h9 VV t Sv Dd cStar S m κ hm hS hLP
  have hκ : ∀ v ∈ VV, 0 ≤ κ v := fun v hv => kappa_nonneg' G v (t v) Dd cStar (κ v) (hLP v hv)
  have hs0 : 0 ≤ (m : ℝ) * ∑ v ∈ VV, κ v := mul_nonneg (Nat.cast_nonneg m) (Finset.sum_nonneg hκ)
  have hp0 := svc_p_ne_zero G v0
  have hfin : Module.Finite G.O G.M := m_finite G h13 hs2
  have hfree : Module.Free G.O G.M := m_free G v0
  have hd : G.dna ≤ G.d := dna_le_d G v0 e hs1
  set τ := tau VV m Dd t with hτ
  set N := prodIdeal G VV m Sv G.M with hN
  set Sig : ℝ := (m : ℝ) * ∑ v ∈ VV, κ v with hSigd
  have hshift : ∀ β : ℕ, AllButLE (p : G.O) G.M N
      ⌊(G.dna : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn VV κ (β + 1)⌋₊ ((τ + β * S) + e) := fun β =>
    Formalism.InvariantFactorPaths.G0.inverse_shift (p : G.O) G.Mna G.M (prodIdeal G VV m Sv G.Mna) N _ _ e hs2
      (prodIdeal_le G VV m Sv G.Mna h12a)
      (prodIdeal_shift G VV m Sv G.Mna G.M _ (fun x hx => hs1 ⟨x, hx, rfl⟩))
      (prodIdeal_le G VV m Sv G.M h12b) (hthm β)
  obtain ⟨ℓ, hℓ, hb⟩ := lengthFromAllBut (p : G.O) hp0 G.M N G.d rfl (e + τ) S VV.card Sig hs0 hSig
    (by
      intro β _
      obtain ⟨C, hCM, hcard, hx⟩ := hshift β
      refine ⟨C, hCM, ?_, fun x hxM => ?_⟩
      · have h0 : (0 : ℝ) ≤ (G.dna : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn VV κ (β + 1) :=
          mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg (Nat.cast_nonneg _) _)) (esymmOn_nonneg VV κ hκ _)
        have hf : (1 : ℝ) ≤ (β + 1).factorial := by
          exact_mod_cast Nat.one_le_iff_ne_zero.mpr (Nat.factorial_ne_zero _)
        have hpw2 : 0 ≤ Sig ^ (β + 1) := pow_nonneg hs0 _
        have hpw : 0 ≤ (G.dna : ℝ) * Sig ^ (β + 1) := mul_nonneg (Nat.cast_nonneg _) hpw2
        calc (C.card : ℝ) ≤ (⌊(G.dna : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn VV κ (β + 1)⌋₊ : ℝ) := by
              exact_mod_cast hcard
          _ ≤ (G.dna : ℝ) * (m : ℝ) ^ (β + 1) * esymmOn VV κ (β + 1) := Nat.floor_le h0
          _ ≤ (G.dna : ℝ) * Sig ^ (β + 1) / ((β + 1).factorial : ℝ) := esymm_clause VV κ hκ m G.dna (β + 1)
          _ ≤ (G.dna : ℝ) * Sig ^ (β + 1) := div_le_self hpw hf
          _ ≤ (G.d : ℝ) * Sig ^ (β + 1) := mul_le_mul_of_nonneg_right (by exact_mod_cast hd) hpw2
      · have he : e + τ + β * S = τ + β * S + e := by ring
        rw [he]
        exact hx x hxM)
    (by
      refine ManyOrbitsP.allBut_mono (allLE G VV m Sv G.M) le_rfl ?_
      calc ∑ v ∈ VV, Sv v ≤ ∑ _v ∈ VV, S := Finset.sum_le_sum hS
        _ = VV.card * S := by simp)
  refine ⟨?_, ?_⟩
  · intro x hx
    refine sat_clause _ N G.M (G.M ⊓ V') hsat ⟨hx.1, ?_, hx.2⟩
    exact Submodule.smul_le_right hx.1.2
  · have hcomap : Submodule.comap (G.M ⊓ V').subtype
        (N ⊓ (Ideal.span {(p : G.O) ^ (e + τ)}) • G.M ⊓ V') =
        Submodule.comap (G.M ⊓ V').subtype (N ⊓ (Ideal.span {(p : G.O) ^ (e + τ)}) • G.M) := by
      ext ⟨x, hx⟩
      simp only [Submodule.mem_comap, Submodule.subtype_apply, Submodule.mem_inf]
      exact ⟨fun h => h.1, fun h => ⟨h, hx.2⟩⟩
    have hinj := inj_clause (N ⊓ (Ideal.span {(p : G.O) ^ (e + τ)}) • G.M) G.M (G.M ⊓ V') inf_le_left
    have hle := Module.length_le_of_injective _ hinj
    rw [hℓ] at hle
    obtain ⟨ℓ', hℓ', hll⟩ := ENat.le_natCast_iff.1 hle
    refine ⟨ℓ', by rw [hcomap]; exact hℓ', ?_⟩
    calc (ℓ' : ℝ) ≤ ℓ := by exact_mod_cast hll
      _ ≤ _ := hb
      _ = _ := by push_cast; ring
end Formalism.MainNotions.FormalGroupSystem.Pf
