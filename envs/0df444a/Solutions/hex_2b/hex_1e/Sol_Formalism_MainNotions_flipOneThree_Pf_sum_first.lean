-- Prove2me | solution 1 for Formalism.MainNotions.flipOneThree.Pf.sum_first
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T22:20:17.723923+00:00
-- url     : https://prove2.me/submissions/b41df9be-058d-4f52-a84c-3d44b95cc3ea

import Definitions.hex_83.hex_44.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_DensityNumericalFacts
import Definitions.hex_da.hex_75.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_ColumnSpanNumericalFacts
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_c2.hex_cf.Thm_Formalism_MainNotions_G_KapIDef_mem_Icc
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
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
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.CountingSumsFrames
open Classical
namespace Formalism.MainNotions.flipOneThree.Pf
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (a ua lb ub c : ℕ) (kf : (ι → ℕ) → (ι → ℕ) → ℝ)
    (hkf : ∀ A B, 0 ≤ kf A B) :
    ∑ A ∈ Fintype.piFinset (fun _ : ι => Finset.Icc a ua), ∑ B ∈ Fintype.piFinset (fun _ : ι => Finset.Icc lb ub),
        (if (∀ s, a + c ≤ A s ∧ lb + c ≤ B s) then kf (fun s => A s - c) (fun s => B s - c) else 1) ≤
      (∑ A ∈ Fintype.piFinset (fun _ : ι => Finset.Icc a ua),
        ∑ B ∈ Fintype.piFinset (fun _ : ι => Finset.Icc lb ub), kf A B) +
      (((Finset.Icc a ua).card : ℝ) ^ Fintype.card ι * ((Finset.Icc lb ub).card : ℝ) ^ Fintype.card ι -
        ((Finset.Icc (a + c) ua).card : ℝ) ^ Fintype.card ι * ((Finset.Icc (lb + c) ub).card : ℝ) ^ Fintype.card ι) := by
  have sub_le : ∀ (lo hi : ℕ) (g : (ι → ℕ) → ℝ), (∀ A, 0 ≤ g A) →
      ∑ A ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (lo + c) hi), g (fun s => A s - c) ≤
        ∑ A ∈ Fintype.piFinset (fun _ : ι => Finset.Icc lo hi), g A := by
    intro lo hi g hg
    have hinj : ∀ x ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (lo + c) hi),
        ∀ y ∈ Fintype.piFinset (fun _ : ι => Finset.Icc (lo + c) hi),
          (fun s => x s - c) = (fun s => y s - c) → x = y := by
      intro x hx y hy hxy
      rw [Fintype.mem_piFinset] at hx hy
      funext s
      have h1 : x s - c = y s - c := congrFun hxy s
      have h2 := Finset.mem_Icc.mp (hx s)
      have h3 := Finset.mem_Icc.mp (hy s)
      omega
    rw [← Finset.sum_image hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro B hB
      rw [Finset.mem_image] at hB
      obtain ⟨A, hA, rfl⟩ := hB
      rw [Fintype.mem_piFinset] at hA ⊢
      intro s
      have := Finset.mem_Icc.mp (hA s)
      show A s - c ∈ Finset.Icc lo hi
      rw [Finset.mem_Icc]
      omega
    · intro A _ _
      exact hg A
  set pa := Fintype.piFinset (fun _ : ι => Finset.Icc a ua) with hpa
  set pb := Fintype.piFinset (fun _ : ι => Finset.Icc lb ub) with hpb
  set qa := Fintype.piFinset (fun _ : ι => Finset.Icc (a + c) ua) with hqa
  set qb := Fintype.piFinset (fun _ : ι => Finset.Icc (lb + c) ub) with hqb
  rw [← Finset.sum_product' (f := fun (A B : ι → ℕ) =>
    (if (∀ s, a + c ≤ A s ∧ lb + c ≤ B s) then kf (fun s => A s - c) (fun s => B s - c) else (1 : ℝ)))]
  rw [Finset.sum_ite]
  have hF : (pa ×ˢ pb).filter (fun x : (ι → ℕ) × (ι → ℕ) => ∀ s, a + c ≤ x.1 s ∧ lb + c ≤ x.2 s) = qa ×ˢ qb := by
    ext ⟨A, B⟩
    simp only [hpa, hpb, hqa, hqb, Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Finset.mem_Icc]
    constructor
    · rintro ⟨⟨hA, hB⟩, hP⟩
      exact ⟨fun s => ⟨(hP s).1, (hA s).2⟩, fun s => ⟨(hP s).2, (hB s).2⟩⟩
    · rintro ⟨hA, hB⟩
      refine ⟨⟨fun s => ⟨?_, (hA s).2⟩, fun s => ⟨?_, (hB s).2⟩⟩, fun s => ⟨(hA s).1, (hB s).1⟩⟩
      · have := hA s; omega
      · have := hB s; omega
  have hcard : ((pa ×ˢ pb).filter (fun x : (ι → ℕ) × (ι → ℕ) => ∀ s, a + c ≤ x.1 s ∧ lb + c ≤ x.2 s)).card +
      ((pa ×ˢ pb).filter (fun x : (ι → ℕ) × (ι → ℕ) => ¬ ∀ s, a + c ≤ x.1 s ∧ lb + c ≤ x.2 s)).card =
        (pa ×ˢ pb).card := by
    first
    | exact Finset.filter_card_add_filter_neg_card_eq_card _
    | exact Finset.card_filter_add_card_filter_not _
    | (rw [← Finset.card_union_of_disjoint (Finset.disjoint_filter_filter_neg _ _ _),
        Finset.filter_union_filter_neg_eq])
    | (rw [← Finset.card_disjoint_union (Finset.disjoint_filter_filter_neg _ _ _),
        Finset.filter_union_filter_neg_eq])
  rw [hF] at hcard ⊢
  have hcS : (pa ×ˢ pb).card = (Finset.Icc a ua).card ^ Fintype.card ι * (Finset.Icc lb ub).card ^ Fintype.card ι := by
    rw [Finset.card_product, hpa, hpb, Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const,
      Finset.prod_const, Finset.card_univ]
  have hcQ : (qa ×ˢ qb).card = (Finset.Icc (a + c) ua).card ^ Fintype.card ι * (Finset.Icc (lb + c) ub).card ^ Fintype.card ι := by
    rw [Finset.card_product, hqa, hqb, Fintype.card_piFinset, Fintype.card_piFinset, Finset.prod_const,
      Finset.prod_const, Finset.card_univ]
  have hneg : ((((pa ×ˢ pb).filter (fun x : (ι → ℕ) × (ι → ℕ) => ¬ ∀ s, a + c ≤ x.1 s ∧ lb + c ≤ x.2 s)).card : ℕ) : ℝ) =
      ((Finset.Icc a ua).card : ℝ) ^ Fintype.card ι * ((Finset.Icc lb ub).card : ℝ) ^ Fintype.card ι -
        ((Finset.Icc (a + c) ua).card : ℝ) ^ Fintype.card ι * ((Finset.Icc (lb + c) ub).card : ℝ) ^ Fintype.card ι := by
    have h := congrArg (fun n : ℕ => (n : ℝ)) hcard
    simp only [Nat.cast_add, hcS, hcQ, Nat.cast_mul, Nat.cast_pow] at h
    linarith
  rw [Finset.sum_const, nsmul_eq_mul, mul_one, hneg, Finset.sum_product]
  gcongr
  calc ∑ A ∈ qa, ∑ B ∈ qb, kf (fun s => A s - c) (fun s => B s - c)
      ≤ ∑ A ∈ qa, ∑ B ∈ pb, kf (fun s => A s - c) B := by
        apply Finset.sum_le_sum
        intro A _
        exact sub_le lb ub (fun B => kf (fun s => A s - c) B) (fun B => hkf _ _)
    _ ≤ ∑ A ∈ pa, ∑ B ∈ pb, kf A B :=
        sub_le a ua (fun A => ∑ B ∈ pb, kf A B)
          (fun A => Finset.sum_nonneg fun B _ => hkf A B)
end Formalism.MainNotions.flipOneThree.Pf
