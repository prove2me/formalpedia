-- Prove2me | solution 1 for GlobalTheory.RowStab.middle_bottom_layers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:25:09.789518+00:00
-- url     : https://prove2.me/submissions/7ddc42cc-594d-4be0-8770-214fd9af44da

import Mathlib
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_ef.hex_fb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsNormalFormStabilizerMeasure
import Definitions.hex_d9.hex_95.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsFundOne
import Definitions.hex_90.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairNormalFormGeometrySummary
import Definitions.hex_38.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermFramePairCommonUnipotentStabiliserSummary
import Definitions.hex_8c.hex_00.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIntegerAddStarEqOneOfIsCMUnram
import Definitions.hex_ec.hex_81.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemIpowSmulOfSmulMem
import Definitions.hex_d0.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianUnipotentGeneratorMapIsometryStatement
import Definitions.hex_c8.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianUnipotentGeneratorMapCompNegStatement
import Definitions.hex_0f.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ReferenceLatticeMemOfMemInnerSpanStatement
import Definitions.hex_91.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_RefLatticeStabilizerMiddleBottomLayers
import Theorems.hex_09.hex_7e.Thm_GlobalTheory_RowStab_pair_mem
import Theorems.hex_ea.hex_cc.Thm_GlobalTheory_RowStab_lat_int
import Theorems.hex_4b.hex_73.Thm_GlobalTheory_RowStab_iso_X
import Theorems.hex_6b.hex_75.Thm_P2M_GlobalTheory_RowStab_e__eq_efb2b04d4493
import Theorems.hex_78.hex_43.Thm_GlobalTheory_RowStab_e_mem_II
import Theorems.hex_9e.hex_93.Thm_P2M_GlobalTheory_RowStab_B_e_e__dda7279163de
import Theorems.hex_d3.hex_6f.Thm_GlobalTheory_RowStab_Wn_B_e
import Theorems.hex_be.hex_ab.Thm_GlobalTheory_RowStab_ref_e
import Theorems.hex_59.hex_2c.Thm_GlobalTheory_RowStab_ref_ist
import Theorems.hex_71.hex_bf.Thm_GlobalTheory_RowStab_ref_coeff
import Theorems.hex_48.hex_45.Thm_GlobalTheory_RowStab_mem_JJ
import Theorems.hex_62.hex_e5.Thm_GlobalTheory_RowStab_gen_fix
import Theorems.hex_a7.hex_31.Thm_GlobalTheory_RowStab_exists_stab
import Theorems.hex_f4.hex_c9.Thm_GlobalTheory_RowStab_gen_ist
import Theorems.hex_c7.hex_34.Thm_GlobalTheory_RowStab_smul_le_Wn
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_DegCnt_NFGeom_e_mem_II
import Theorems.hex_23.hex_b8.Thm_GlobalTheory_DegCnt_NF_geometry
import Theorems.hex_d6.hex_a1.Thm_GlobalTheory_HermLat_mem_perp_iff
import Theorems.hex_7e.hex_1e.Thm_GlobalTheory_RowStab_mem_ipow_of_mul
import Theorems.hex_8f.hex_cc.Thm_GlobalTheory_RowStab_mem_ipow_smul_of_smul_mem
import Theorems.hex_91.hex_88.Thm_GlobalTheory_T_referenceLattice_mem_of_mem_innerSpan
import Theorems.hex_18.hex_fd.Thm_GlobalTheory_UnipStab_common_unipotent_stabiliser
import Theorems.hex_fe.hex_70.Thm_GlobalTheory_exists_integer_add_star_eq_one_of_isCMUnram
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
open NumberField MeasureTheory Matrix Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.DegVol
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory.RowStab
namespace GlobalTheory.RowStab
theorem _root_.solution : ∀ (K V : Type) [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] (H : HermSpace K V), Formalism.HermitianLatticesTheory.IsCMUnram K → ∀ (r : ℕ), ∀ (N : NF H r), ∀ L : Submodule (𝓞 K) V, IsUnimodMod H L (uPerp N.F N.F') (II N.F N.F') → N.F.z ∈ L → (∀ s ∈ N.Gam (N.Ref L), (∀ a : Fin r, s (N.F.e a.castSucc) = N.F.e a.castSucc) → ∀ b : Fin r, N.j ≤ b.val → ∃ ρ ∈ ipow N.𝔡 (-((r : ℤ) - b.val)) • (L ⊓ rs (𝓞 K) N.Wn), s (N.ist b) - N.ist b - ρ ∈ II N.F N.F') ∧ (∀ ρ : Fin r → V, (∀ b : Fin r, ρ b ∈ ipow N.𝔡 (-((r : ℤ) - b.val)) • (L ⊓ rs (𝓞 K) N.Wn)) → ∃ s ∈ N.Gam (N.Ref L), (∀ a : Fin r, s (N.F.e a.castSucc) = N.F.e a.castSucc) ∧ ∀ b : Fin r, N.j ≤ b.val → s (N.ist b) - N.ist b - ρ b ∈ II N.F N.F') ∧ (∀ s ∈ N.Gam (N.Ref L), (∀ a : Fin r, s (N.F.e a.castSucc) = N.F.e a.castSucc) → (∀ b : Fin r, N.j ≤ b.val → s (N.ist b) - N.ist b ∈ II N.F N.F') → ∀ a b : Fin r, N.j ≤ a.val → N.j ≤ b.val → H.B (s (N.ist b)) (N.ist a) ∈ ipow N.𝔡 (-((r : ℤ) - a.val) - ((r : ℤ) - b.val)) ∧ H.B (s (N.ist b)) (N.ist a) + star (H.B (s (N.ist a)) (N.ist b)) = 0) ∧ ∀ S : Fin r → Fin r → K, (∀ a b, S a b ∈ ipow N.𝔡 (-((r : ℤ) - a.val) - ((r : ℤ) - b.val)) ∧ S a b + star (S b a) = 0) → ∃ s ∈ N.Gam (N.Ref L), (∀ a : Fin r, s (N.F.e a.castSucc) = N.F.e a.castSucc) ∧ ∀ b : Fin r, N.j ≤ b.val → s (N.ist b) = N.ist b + ∑ a : Fin r, (if N.j ≤ a.val then S a b else 0) • N.F.e a.castSucc := by
  intro K V _ _ _ _ _ _ _ _ H hK r N L hLu hz
  have geo := GlobalTheory.DegCnt.NF.geometry K V H hK r N
  have cus := GlobalTheory.UnipStab.common_unipotent_stabiliser K V H hK r N
  have hzW : N.F.z ∈ N.Wn := by
    rw [geo.2.2.2.2.1]; exact Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
  have hL := lat_int hLu
  have hisomR : ∀ s ∈ N.R, ∀ x y, H.B (s x) (s y) = H.B x y := fun s hs => ((cus.1 s).mp hs).1.1
  have hmap : ∀ s ∈ N.Gam (N.Ref L), ∀ v ∈ N.Ref L, s v ∈ N.Ref L := by
    intro s hs v hv
    have h2 : s • N.Ref L = N.Ref L := (Subgroup.mem_inf.mp hs).2
    rw [← h2]
    exact Submodule.mem_map_of_mem (f := (s : V →ₗ[K] V).restrictScalars (𝓞 K)) hv
  refine ⟨?_, ?_, ?_, ?_⟩
  ·
    intro s hs hfix b hb
    have hsR : s ∈ N.R := (Subgroup.mem_inf.mp hs).1
    set d := s (N.ist b) - N.ist b with hd
    set ρ := d - ∑ a ∈ JJ N, H.B d (N.ist a) • N.F.e a.castSucc with hρdef
    have hdX : ∀ a : Fin r, H.B d (N.F.e a.castSucc) = 0 := by
      intro a
      have := hisomR s hsR (N.ist b) (N.F.e a.castSucc)
      rw [hfix a] at this
      rw [hd, map_sub, LinearMap.sub_apply, this, sub_self]
    have hdX' : ∀ a : Fin r, a.val < N.j → H.B d (N.F'.e a.castSucc) = 0 := by
      intro a ha
      have hs' : s⁻¹ ∈ N.R := inv_mem hsR
      have hin : s⁻¹ (N.F'.e a.castSucc) - N.F'.e a.castSucc ∈ N.F'.Xa a.val := ((cus.1 s⁻¹).mp hs').2.2.2.1 a
      have hker : N.F'.Xa a.val ≤ LinearMap.ker (H.B (N.ist b)) := by
        refine Submodule.span_le.mpr ?_
        rintro _ ⟨a', ha', rfl⟩
        show H.B (N.ist b) (N.F'.e a'.castSucc) = 0
        rw [← H.herm, N.ist_e' a' b (lt_trans ha' ha) hb, star_zero]
      have e1 : H.B (s (N.ist b)) (N.F'.e a.castSucc) = H.B (N.ist b) (s⁻¹ (N.F'.e a.castSucc)) := by
        have := hisomR s hsR (N.ist b) (s⁻¹ (N.F'.e a.castSucc))
        rw [← this]
        congr 1
        show N.F'.e a.castSucc = (s * s⁻¹) (N.F'.e a.castSucc)
        rw [mul_inv_cancel]; rfl
      have h0 : H.B (N.ist b) (s⁻¹ (N.F'.e a.castSucc) - N.F'.e a.castSucc) = 0 := hker hin
      rw [map_sub] at h0
      rw [hd, map_sub, LinearMap.sub_apply, e1, sub_eq_zero.mp h0, sub_self]
    have hρX : ∀ a : Fin r, H.B ρ (N.F.e a.castSucc) = 0 := by
      intro a
      rw [hρdef, map_sub, LinearMap.sub_apply, hdX a, map_sum, LinearMap.sum_apply]
      simp [N.F.iso]
    have hρW : ρ ∈ N.Wn := by
      show ρ ∈ perp H _
      rw [mem_perp_iff]
      intro x hx
      suffices h : N.F.X ⊔ N.F'.X ⊔ N.Ist ≤ LinearMap.ker (H.B ρ) from h hx
      refine sup_le (sup_le ?_ ?_) ?_
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, -, rfl⟩
        exact hρX a
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, -, rfl⟩
        show H.B ρ (N.F'.e a.castSucc) = 0
        by_cases ha : N.j ≤ a.val
        · rw [e'_eq N a ha, map_smulₛₗ, hρX a, smul_zero]
        · rw [hρdef, map_sub, LinearMap.sub_apply, hdX' a (lt_of_not_ge ha), map_sum, LinearMap.sum_apply]
          simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
          rw [Finset.sum_eq_zero fun a' ha' => by rw [B_e_e' N a a' ((mem_JJ N a').mp ha'), mul_zero], sub_zero]
      · refine Submodule.span_le.mpr ?_
        rintro _ ⟨a, ha, rfl⟩
        show H.B ρ (N.ist a) = 0
        rw [hρdef, map_sub, LinearMap.sub_apply, map_sum, LinearMap.sum_apply]
        simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
        rw [Finset.sum_congr rfl (g := fun a' => if a' = a then H.B d (N.ist a) else 0)]
        · rw [Finset.sum_ite_eq']; simp [(mem_JJ N a).mpr ha]
        · intro a' _
          rw [N.ist_e a' a ha]; split_ifs with h <;> simp [h]
    refine ⟨ρ, ?_, ?_⟩
    · apply mem_ipow_smul_of_smul_mem N.𝔡_ne
      intro t ht
      rw [neg_neg] at ht
      have h1 : t • N.ist b ∈ N.Ref L := ref_ist N L hb ht
      have h2 : t • d ∈ N.Ref L := by
        rw [hd, smul_sub, ← LinearEquiv.map_smul]
        exact sub_mem (hmap s hs _ h1) h1
      have h3 : t • ρ ∈ N.Ref L := by
        rw [hρdef, smul_sub, Finset.smul_sum]
        refine sub_mem h2 (Submodule.sum_mem _ fun a ha => ?_)
        rw [smul_smul]
        refine ref_e N L ?_
        have := ref_coeff N L a ((mem_JJ N a).mp ha) _ h2
        rwa [map_smul, LinearMap.smul_apply, smul_eq_mul] at this
      have h4 : t • ρ ∈ N.Wn := N.Wn.smul_mem t hρW
      exact ⟨GlobalTheory.T.referenceLattice_mem_of_mem_innerSpan K V H hK r N L hz _ h3 h4, h4⟩
    · show d - ρ ∈ _
      rw [hρdef, sub_sub_cancel]
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (e_mem_II N a ((mem_JJ N a).mp ha))
  ·
    intro ρ hρ
    obtain ⟨w0, hw0⟩ := GlobalTheory.exists_integer_add_star_eq_one_of_isCMUnram K hK
    have hρW : ∀ b, ρ b ∈ N.Wn := fun b => smul_le_Wn N L _ (hρ b)
    have hM : ∀ x ∈ L ⊓ rs (𝓞 K) N.Wn, ∀ y ∈ L ⊓ rs (𝓞 K) N.Wn, H.B x y ∈ (1 : Submodule (𝓞 K) K) :=
      fun x hx y hy => hL x hx.1 y hy.1
    let c : Fin r → Fin r → K := fun a b =>
      if a < b then -H.B (ρ b) (ρ a) else if a = b then -((w0 : K) * H.B (ρ a) (ρ a)) else 0
    have hrel : ∀ a b, star (c a b) + c b a + H.B (ρ a) (ρ b) = 0 := by
      intro a b
      rcases lt_trichotomy a b with h | h | h
      · simp only [c, if_pos h, if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h), star_neg, H.herm]; ring
      · subst h
        simp only [c, lt_irrefl, if_false, if_true, star_neg, star_mul', H.herm]
        linear_combination (-(H.B (ρ a) (ρ a))) * hw0
      · simp only [c, if_neg (not_lt.mpr h.le), if_neg (ne_of_gt h), if_pos h, star_zero]; ring
    have hcI : ∀ a b : Fin r, N.j ≤ a.val → N.j ≤ b.val →
        c a b ∈ ipow N.𝔡 (-((r : ℤ) - a.val) - ((r : ℤ) - b.val)) := by
      intro a b ha hb
      have h1 : ∀ a b : Fin r, H.B (ρ b) (ρ a) ∈ ipow N.𝔡 (-((r : ℤ) - a.val) - ((r : ℤ) - b.val)) := by
        intro a b
        have := pair_mem N.𝔡_ne N.𝔡_star hM (hρ b) (hρ a)
        rwa [show -((r : ℤ) - b.val) + -((r : ℤ) - a.val) = -((r : ℤ) - a.val) - ((r : ℤ) - b.val) by ring]
          at this
      simp only [c]
      split_ifs with h h'
      · exact neg_mem (h1 a b)
      · subst h'
        refine neg_mem ?_
        have h2 := Submodule.smul_mem (ipow N.𝔡 (-((r : ℤ) - a.val) - ((r : ℤ) - a.val))) w0 (h1 a a)
        rw [Algebra.smul_def] at h2
        exact h2
      · exact zero_mem _
    obtain ⟨s, hs, hsv⟩ := exists_stab hK N L hz hzW hL ρ c hρW (fun b _ => hρ b) hcI hrel
    refine ⟨s, hs, fun a => ?_, fun b hb => ?_⟩
    · rw [hsv, gen_fix (JJ N) (eF N) ρ c (fun b _ => N.F.iso a b)
        (fun b _ => by rw [← H.herm, Wn_B_e N (hρW b) a, star_zero])]
    · rw [hsv, gen_ist N ρ c hρW b hb, add_sub_cancel_left, add_sub_cancel_left]
      exact Submodule.sum_mem _ fun a ha => Submodule.smul_mem _ _ (e_mem_II N a ((mem_JJ N a).mp ha))
  ·
    intro s hs _ hI a b ha hb
    have hsR : s ∈ N.R := (Subgroup.mem_inf.mp hs).1
    constructor
    · have := mem_ipow_of_mul N.𝔡_ne (m := -((r : ℤ) - b.val)) (n := -((r : ℤ) - a.val))
        (x := H.B (s (N.ist b)) (N.ist a)) (fun t ht => by
          rw [neg_neg] at ht
          have h1 := ref_coeff N L a ha _ (hmap s hs _ (ref_ist N L hb ht))
          rwa [LinearEquiv.map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1)
      rwa [show -((r : ℤ) - b.val) + -((r : ℤ) - a.val) = -((r : ℤ) - a.val) - ((r : ℤ) - b.val) by ring]
        at this
    · have hiso := hisomR s hsR (N.ist b) (N.ist a)
      have hX := iso_X N.F _ (hI b hb).1 _ (hI a ha).1
      have e1 : s (N.ist b) = N.ist b + (s (N.ist b) - N.ist b) := by abel
      have e2 : s (N.ist a) = N.ist a + (s (N.ist a) - N.ist a) := by abel
      set ib := s (N.ist b) - N.ist b
      set ia := s (N.ist a) - N.ist a
      rw [e1, e2] at hiso ⊢
      simp only [map_add, LinearMap.add_apply, star_add, H.herm] at hiso ⊢
      simp only [N.ist_iso b a hb ha, N.ist_iso a b ha hb, hX, zero_add, add_zero] at hiso ⊢
      linear_combination hiso
  ·
    intro S hS
    have hrel : ∀ a b, star (S a b) + S b a + H.B ((0 : Fin r → V) a) ((0 : Fin r → V) b) = 0 := by
      intro a b
      have := (hS b a).2
      simp only [Pi.zero_apply, map_zero, LinearMap.zero_apply, add_zero]
      rw [add_comm]; exact this
    obtain ⟨s, hs, hsv⟩ := exists_stab hK N L hz hzW hL 0 S (fun _ => zero_mem _) (fun _ _ => zero_mem _)
      (fun a b _ _ => (hS a b).1) hrel
    refine ⟨s, hs, fun a => ?_, fun b hb => ?_⟩
    · rw [hsv, gen_fix (JJ N) (eF N) 0 S (fun b _ => N.F.iso a b) (fun b _ => by simp)]
    · rw [hsv, gen_ist N 0 S (fun _ => zero_mem _) b hb, Pi.zero_apply, zero_add, JJ, Finset.sum_filter]
      congr 1
      refine Finset.sum_congr rfl fun a _ => ?_
      split_ifs <;> simp
end GlobalTheory.RowStab
