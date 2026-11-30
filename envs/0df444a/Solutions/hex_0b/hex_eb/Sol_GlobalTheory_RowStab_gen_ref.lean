-- Prove2me | solution 1 for GlobalTheory.RowStab.gen_ref
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:16:32.970417+00:00
-- url     : https://prove2.me/submissions/bb9d4756-45f9-4d53-96d3-9e2a5e1094a1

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
import Theorems.hex_34.hex_76.Thm_GlobalTheory_RowStab_mem_one_smul
import Theorems.hex_09.hex_7e.Thm_GlobalTheory_RowStab_pair_mem
import Theorems.hex_7b.hex_fd.Thm_P2M_GlobalTheory_RowStab_B_e__e_e8680c3b3a81
import Theorems.hex_d3.hex_6f.Thm_GlobalTheory_RowStab_Wn_B_e
import Theorems.hex_18.hex_1b.Thm_P2M_GlobalTheory_RowStab_Wn_B_e__3e6e6d0bd3be
import Theorems.hex_f6.hex_02.Thm_GlobalTheory_RowStab_Wn_B_ist
import Theorems.hex_4b.hex_1c.Thm_GlobalTheory_RowStab_B_ist_e
import Theorems.hex_10.hex_23.Thm_GlobalTheory_RowStab_line_le
import Theorems.hex_be.hex_ab.Thm_GlobalTheory_RowStab_ref_e
import Theorems.hex_98.hex_e6.Thm_P2M_GlobalTheory_RowStab_ref_e__6d5c76ca35cd
import Theorems.hex_59.hex_2c.Thm_GlobalTheory_RowStab_ref_ist
import Theorems.hex_83.hex_27.Thm_GlobalTheory_RowStab_ref_Wn
import Theorems.hex_48.hex_45.Thm_GlobalTheory_RowStab_mem_JJ
import Theorems.hex_62.hex_e5.Thm_GlobalTheory_RowStab_gen_fix
import Theorems.hex_df.hex_49.Thm_GlobalTheory_RowStab_gen_perp
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_f1.hex_dc.Thm_GlobalTheory_DegCnt_ReflectionLatticeMembership_line_le
import Theorems.hex_24.hex_7e.Thm_GlobalTheory_RowStab_gen_apply
import Theorems.hex_18.hex_27.Thm_GlobalTheory_RowStab_ipow_mul_mem
import Theorems.hex_ba.hex_20.Thm_GlobalTheory_RowStab_smul_mem_of_mem_ipow_smul
import Theorems.hex_ad.hex_f9.Thm_GlobalTheory_RowStab_star_mem_ipow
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
open GlobalTheory GlobalTheory.RowStab
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ}
variable (N : NF H r) (L : Submodule (𝓞 K) V)
namespace GlobalTheory.RowStab
theorem _root_.solution (hz : N.F.z ∈ L) (hzW : N.F.z ∈ N.Wn) (hL : ∀ x ∈ L, ∀ y ∈ L, H.B x y ∈ (1 : Submodule (𝓞 K) K))
    (ρ : Fin r → V) (c : Fin r → Fin r → K) (hρW : ∀ b, ρ b ∈ N.Wn)
    (hρ : ∀ b : Fin r, N.j ≤ b.val → ρ b ∈ ipow N.𝔡 (-((r : ℤ) - b.val)) • (L ⊓ rs (𝓞 K) N.Wn))
    (hcI : ∀ a b : Fin r, N.j ≤ a.val → N.j ≤ b.val → c a b ∈ ipow N.𝔡 (-((r : ℤ) - a.val) - ((r : ℤ) - b.val))) :
    ∀ v ∈ N.Ref L, gen H (JJ N) (eF N) ρ c v ∈ N.Ref L := by
  set g := gen H (JJ N) (eF N) ρ c with hg
  have hM : ∀ x ∈ L ⊓ rs (𝓞 K) N.Wn, ∀ y ∈ L ⊓ rs (𝓞 K) N.Wn, H.B x y ∈ (1 : Submodule (𝓞 K) K) :=
    fun x hx y hy => hL x hx.1 y hy.1

  have hW : ∀ w ∈ L ⊓ rs (𝓞 K) N.Wn, g w ∈ N.Ref L := by
    intro w hw
    rw [hg, gen_perp (JJ N) (eF N) ρ c (fun b _ => Wn_B_e N hw.2 b)]
    refine sub_mem (ref_Wn N L hw.1 hw.2) (Submodule.sum_mem _ fun b hb => ?_)
    refine ref_e N L ?_
    have h1 := pair_mem N.𝔡_ne N.𝔡_star hM (hρ b ((mem_JJ N b).mp hb)) (mem_one_smul (𝔡 := N.𝔡) hw)
    rw [add_zero] at h1
    have h2 := star_mem_ipow N.𝔡_ne N.𝔡_star _ h1
    rwa [H.herm] at h2
  let Q : Submodule (𝓞 K) V := (N.Ref L).comap (g.restrictScalars (𝓞 K))
  have hQ : ∀ v, v ∈ Q ↔ g v ∈ N.Ref L := fun v => Iff.rfl
  suffices h : N.Ref L ≤ Q from fun v hv => (hQ v).mp (h hv)
  refine sup_le (sup_le (sup_le (sup_le ?_ ?_) ?_) ?_) ?_
  · refine iSup_le fun a => line_le.mpr fun t ht => (hQ _).mpr ?_
    rw [hg, gen_fix]
    · exact ref_e N L ht
    · intro b _; simp [eF, N.F.iso]
    · intro b _
      rw [map_smul, LinearMap.smul_apply, ← H.herm, Wn_B_e N (hρW b) a]; simp
  · refine iSup_le fun a => iSup_le fun ha => line_le.mpr fun t ht => (hQ _).mpr ?_
    rw [hg, gen_fix]
    · exact ref_e' N L ha ht
    · intro b hb; rw [map_smul, LinearMap.smul_apply]; simp [eF, B_e'_e N a b ((mem_JJ N b).mp hb)]
    · intro b _
      rw [map_smul, LinearMap.smul_apply, ← H.herm, Wn_B_e' N (hρW b) a]; simp
  · refine line_le.mpr fun t ht => (hQ _).mpr ?_
    obtain ⟨o, rfl⟩ := Submodule.mem_one.mp ht
    rw [algebraMap_smul, LinearMap.map_smul_of_tower]
    exact (N.Ref L).smul_mem o (hW _ ⟨hz, hzW⟩)
  · refine iSup_le fun a => iSup_le fun ha => line_le.mpr fun t ht => (hQ _).mpr ?_
    rw [hg, gen_apply]
    refine add_mem (ref_ist N L ha ht) (Submodule.sum_mem _ fun b hb => ?_)
    have hb' := (mem_JJ N b).mp hb
    have e1 : H.B (t • N.ist a) (eF N b) = if b = a then t else 0 := by
      rw [map_smul, LinearMap.smul_apply, eF, B_ist_e N b a ha]; split_ifs <;> simp
    have e2 : H.B (t • N.ist a) (ρ b) = 0 := by
      rw [map_smul, LinearMap.smul_apply, ← H.herm, Wn_B_ist N (hρW b) a ha]; simp
    rw [e1, e2, zero_smul, sub_zero]
    split_ifs with hba
    · subst hba
      refine add_mem ?_ (Submodule.sum_mem _ fun a' ha' => ref_e N L ?_)
      · have : t ∈ ipow N.𝔡 (-(-((r : ℤ) - b.val))) := by rwa [neg_neg]
        have := smul_mem_of_mem_ipow_smul N.𝔡_ne (hρ b hb') this
        exact ref_Wn N L this.1 this.2
      · have := ipow_mul_mem N.𝔡_ne (hcI a' b ((mem_JJ N a').mp ha') hb') ht
        unfold NF.aa; convert this using 2; ring
    · simp
  · intro w hw
    exact (hQ _).mpr (hW w hw)
end GlobalTheory.RowStab
