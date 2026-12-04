-- Prove2me | solution 1 for GlobalTheory.IndexTwoPatch.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-03T20:44:25.344415+00:00
-- url     : https://prove2.me/submissions/1442a594-dcbb-47f4-b908-e4974dea15b6

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_c2.hex_37.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExtensionRepIndexTwoOfTraceInvariantStatement
import Definitions.hex_d7.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_FiniteQuadraticCharactersInAdjointStatement
import Definitions.hex_66.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsExtensionRepIndexTwoOfTraceInvariant
import Definitions.hex_1b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjOnInterQuadraticKernelsOfTraceEqStatement
import Definitions.hex_5f.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRepPatchTwistStatement
import Definitions.hex_f1.hex_a1.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_IntertwinerZeroOfCharacterTwist
import Definitions.hex_3e.hex_6a.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_IntertwinerZeroOfQuadraticTwists
import Definitions.hex_b2.hex_16.Def_PositivityTheory_AutomorphicForms_PublishedInputs_RealGaloisRepresentations_IwahoriSphericalTransfer_EqOneOrEqOfKer
import Theorems.hex_f8.hex_5f.Thm_GlobalTheory_IndexTwoPatch_eq_one_or_eq_of_ker
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_93.hex_00.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_Equi_trans
import Theorems.hex_5e.hex_97.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_succ
import Theorems.hex_82.hex_d3.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_succ_zero
import Theorems.hex_7b.hex_30.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_succ
import Theorems.hex_9c.hex_4e.Thm_Formalism_GaloisIrreducibility_BorderedIndexCases_bord_zero_zero
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_ad.hex_67.Thm_Formalism_ResultantValuation_LaplaceProof_glue_castAdd
import Theorems.hex_0d.hex_a9.Thm_Formalism_ResultantValuation_LaplaceProof_glue_natAdd
import Theorems.hex_db.hex_4d.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_castAdd
import Theorems.hex_ca.hex_0f.Thm_Formalism_ResultantValuation_LaplaceProof_shuffle_natAdd
import Theorems.hex_97.hex_e0.Thm_GlobalTheory_IndexTwoExt_continuous_of_open
import Theorems.hex_84.hex_00.Thm_GlobalTheory_IndexTwoExt_isSSRep_of_ker
import Theorems.hex_e7.hex_fb.Thm_GlobalTheory_QuadKernelConj_isSSRep_ker
import Theorems.hex_01.hex_4d.Thm_GlobalTheory_T_conj_on_inter_quadraticKernels_of_trace_eq
import Theorems.hex_cc.hex_a1.Thm_GlobalTheory_T_exists_extension_rep_index_two_of_trace_invariant
import Theorems.hex_58.hex_b4.Thm_GlobalTheory_T_exists_rep_agreeing_on_kernels
import Theorems.hex_06.hex_a9.Thm_GlobalTheory_T_intertwiner_zero_of_character_twist
import Theorems.hex_02.hex_46.Thm_GlobalTheory_T_intertwiner_zero_of_quadratic_twists
import Theorems.hex_7f.hex_a0.Thm_P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
import Theorems.hex_1b.hex_8c.Thm_P2M_GlobalTheory_T_finite_quadratic_characters_in_adjoint__8f39c10363ee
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
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_succ_zero
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_succ
attribute [local simp] Formalism.GaloisIrreducibility.BorderedIndexCases.bord_zero_zero
attribute [local simp] Formalism.GradedWeylDivisibility.rowDivL_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.glue_natAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_castAdd
attribute [local simp] Formalism.ResultantValuation.LaplaceProof.shuffle_natAdd
attribute [local simp] P2M_Formalism_GaloisIrreducibility_BorderedIndexCases_zero_ne_succ__49ef2f236cb8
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


section
open Formalism.MainNotions.N
namespace GlobalTheory.IndexTwoPatch
private theorem exists_ne_zero_smul_mem_of_mem_span' {Γ k : Type} [Group Γ] [Field k] [CharZero k] (n : ℕ)
    (ρ₀ ρj : Γ →* GL (Fin n) k) (η₀ η : Γ →* ℤˣ) (t : Γ) (ht : η₀ t = -1)
    (h0 : IsSSRep ρ₀) (hj : IsSSRep ρj)
    (htr : ∀ g, η₀ g = 1 → η g = 1 →
      ((ρ₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace = ((ρj g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace)
    (hne1 : η ≠ 1) (hne2 : η ≠ η₀)
    (hB1 : ∀ X : Matrix (Fin n) (Fin n) k, (∀ g, (ρ₀ g : Matrix (Fin n) (Fin n) k) * X = (((η g : ℤˣ) : ℤ) : k) • (X * (ρ₀ g : Matrix (Fin n) (Fin n) k))) → X = 0)
    (hB2 : ∀ X : Matrix (Fin n) (Fin n) k, (∀ g, (ρ₀ g : Matrix (Fin n) (Fin n) k) * X = ((((η * η₀) g : ℤˣ) : ℤ) : k) • (X * (ρ₀ g : Matrix (Fin n) (Fin n) k))) → X = 0) :
    ∃ ρ : Γ →* GL (Fin n) k, (∀ g, η₀ g = 1 → ρ g = ρ₀ g) ∧ IsSSRep ρ ∧
      ∀ g, η g = 1 → ((ρ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace = ((ρj g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace := by
  obtain ⟨P, hP⟩ := GlobalTheory.T.conj_on_inter_quadraticKernels_of_trace_eq Γ k n ρ₀ ρj η₀ η h0 hj htr
  have hs : ∃ s, η₀ s = 1 ∧ η s = -1 := by
    by_contra hc
    push_neg at hc
    have h4 : ∀ s, η₀ s = 1 → η s = 1 := fun s hs =>
      (Int.units_eq_one_or (η s)).resolve_right (hc s hs)
    rcases eq_one_or_eq_of_ker η₀ η h4 with h | h
    · exact hne1 h
    · exact hne2 h
  obtain ⟨s, hs0, hs1⟩ := hs
  have hY := GlobalTheory.T.intertwiner_zero_of_character_twist Γ k n ρ₀ η₀ η hB1 hB2
  obtain ⟨ρ, hρ0, hρ1⟩ := GlobalTheory.T.exists_rep_agreeing_on_kernels Γ k n ρ₀ ρj η₀ η P s hs0 hs1 hP
    (fun Y hYc => hY Y hYc s hs0)
  refine ⟨ρ, hρ0, ?_, ?_⟩
  · apply GlobalTheory.IndexTwoExt.isSSRep_of_ker η₀ t ht
    have he : ρ.comp η₀.ker.subtype = ρ₀.comp η₀.ker.subtype := by
      refine MonoidHom.ext fun x => ?_
      exact hρ0 x x.2
    rw [he]
    exact GlobalTheory.QuadKernelConj.isSSRep_ker ρ₀ η₀ h0
  · intro g hg
    rw [hρ1 g hg, Units.val_mul, Units.val_mul, Matrix.trace_mul_comm, ← mul_assoc, Units.inv_mul, one_mul]
end GlobalTheory.IndexTwoPatch
end

set_option autoImplicit false
open Formalism.MainNotions.N
open GlobalTheory GlobalTheory.IndexTwoPatch
namespace GlobalTheory.IndexTwoPatch
theorem _root_.solution : ∀ (Γ k : Type) [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ] [Field k] [CharZero k] [IsAlgClosed k] [TopologicalSpace k] [IsTopologicalRing k] (n : ℕ) (ι : Type) [Infinite ι] (η : ι → (Γ →* ℤˣ)), Function.Injective η → (∀ i, IsOpen ((η i).ker : Set Γ)) → ∀ r : ∀ i, (η i).ker →* GL (Fin n) k, (∀ i, Continuous (r i) ∧ IsSSRep (r i)) → (∀ i (g : Γ) (h h' : (η i).ker), (h' : Γ) = g * h * g⁻¹ → ((r i h' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace = ((r i h : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace) → (∀ i j (h : (η i).ker) (h' : (η j).ker), (h : Γ) = h' → ((r i h : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace = ((r j h' : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace) → ∃ ρ : Γ →* GL (Fin n) k, Continuous ρ ∧ IsSSRep ρ ∧ ∀ᶠ j in Filter.cofinite, ∀ h : (η j).ker, ((ρ (h : Γ) : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace = ((r j h : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace := by
  intro Γ k _ _ _ _ _ _ _ _ n ι _ η hinj hopen r hr hconj hcomp
  have hext : ∀ i, ∃ ρ : Γ →* GL (Fin n) k, Continuous ρ ∧ IsSSRep ρ ∧ ∀ h : (η i).ker, ρ h = r i h :=
    fun i => GlobalTheory.T.exists_extension_rep_index_two_of_trace_invariant Γ k n (η i) (hopen i) (r i) (hr i).1 (hr i).2 (hconj i)
  choose ρe hρc hρs hρr using hext
  obtain ⟨i₀, hi₀⟩ : ∃ i, η i ≠ 1 := by
    by_contra hc
    push_neg at hc
    obtain ⟨a, b, hab⟩ := exists_pair_ne ι
    exact hab (hinj ((hc a).trans (hc b).symm))
  obtain ⟨t, ht⟩ : ∃ t, η i₀ t = -1 := by
    by_contra hc
    push_neg at hc
    exact hi₀ (MonoidHom.ext fun x => by simpa using (Int.units_eq_one_or _).resolve_right (hc x))
  obtain ⟨B, hBdef⟩ : ∃ B : Set (Γ →* ℤˣ), B = {χ | ∃ X : Matrix (Fin n) (Fin n) k, X ≠ 0 ∧
      ∀ g, ((ρe i₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * X =
        (((χ g : ℤˣ) : ℤ) : k) • (X * ((ρe i₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))} := ⟨_, rfl⟩
  have hB : B.Finite := by
    rw [hBdef]
    exact GlobalTheory.T.finite_quadratic_characters_in_adjoint' Γ k n (ρe i₀)
  have notB : ∀ χ : Γ →* ℤˣ, χ ∉ B → ∀ X : Matrix (Fin n) (Fin n) k,
      (∀ g, ((ρe i₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k) * X =
        (((χ g : ℤˣ) : ℤ) : k) • (X * ((ρe i₀ g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k))) → X = 0 := by
    intro χ hχ X hX
    by_contra hX0
    rw [hBdef] at hχ
    exact hχ ⟨X, hX0, hX⟩
  have htrc : ∀ i j (g : Γ), η i g = 1 → η j g = 1 →
      ((ρe i g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace =
        ((ρe j g : GL (Fin n) k) : Matrix (Fin n) (Fin n) k).trace := by
    intro i j g gi gj
    have e1 : ρe i g = r i ⟨g, gi⟩ := hρr i ⟨g, gi⟩
    have e2 : ρe j g = r j ⟨g, gj⟩ := hρr j ⟨g, gj⟩
    rw [e1, e2]
    exact hcomp i j ⟨g, gi⟩ ⟨g, gj⟩ rfl
  have hS1 : {χ : Γ →* ℤˣ | ¬ (χ ∉ B ∧ χ * η i₀ ∉ B ∧ χ ≠ 1 ∧ χ ≠ η i₀)}.Finite := by
    apply ((hB.union (Set.Finite.preimage (f := fun χ => χ * η i₀)
      (fun _ _ _ _ h => mul_right_cancel h) hB)).union (Set.toFinite {1, η i₀})).subset
    intro χ hχ
    simp only [Set.mem_setOf_eq, not_and_or, not_not] at hχ
    rcases hχ with h | h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr (by simp [h])
    · exact Or.inr (by simp [h])
  obtain ⟨j₁, hj₁⟩ := (Set.Finite.preimage (f := η) (fun _ _ _ _ h => hinj h) hS1).infinite_compl.nonempty
  have P1 : η j₁ ∉ B ∧ η j₁ * η i₀ ∉ B ∧ η j₁ ≠ 1 ∧ η j₁ ≠ η i₀ := not_not.mp hj₁
  have hS2 : {χ : Γ →* ℤˣ | ¬ ((χ ∉ B ∧ χ * η i₀ ∉ B ∧ χ ≠ 1 ∧ χ ≠ η i₀) ∧
      η j₁ * χ ∉ B ∧ η j₁ * χ * η i₀ ∉ B)}.Finite := by
    apply ((hS1.union (Set.Finite.preimage (f := fun χ => η j₁ * χ)
      (fun _ _ _ _ h => mul_left_cancel h) hB)).union (Set.Finite.preimage (f := fun χ => η j₁ * χ * η i₀)
      (fun _ _ _ _ h => mul_left_cancel (mul_right_cancel h)) hB)).subset
    intro χ hχ
    simp only [Set.mem_setOf_eq] at hχ
    by_cases h1 : (χ ∉ B ∧ χ * η i₀ ∉ B ∧ χ ≠ 1 ∧ χ ≠ η i₀)
    · by_cases h2 : η j₁ * χ ∉ B
      · have h3 : η j₁ * χ * η i₀ ∈ B := by
          by_contra h3
          exact hχ ⟨h1, h2, h3⟩
        exact Or.inr h3
      · exact Or.inl (Or.inr (not_not.mp h2))
    · exact Or.inl (Or.inl h1)
  have hev : ∀ᶠ j in Filter.cofinite, ((η j ∉ B ∧ η j * η i₀ ∉ B ∧ η j ≠ 1 ∧ η j ≠ η i₀) ∧
      η j₁ * η j ∉ B ∧ η j₁ * η j * η i₀ ∉ B) :=
    Filter.eventually_cofinite.2 (Set.Finite.preimage (f := η) (fun _ _ _ _ h => hinj h) hS2)
  obtain ⟨ρ₁, hρ1a, hρ1s, hρ1t⟩ := exists_ne_zero_smul_mem_of_mem_span' n (ρe i₀) (ρe j₁) (η i₀) (η j₁) t ht (hρs i₀) (hρs j₁)
    (fun g g0 g1 => htrc i₀ j₁ g g0 g1) P1.2.2.1 P1.2.2.2 (notB _ P1.1) (notB _ P1.2.1)
  refine ⟨ρ₁, ?_, hρ1s, ?_⟩
  · exact GlobalTheory.IndexTwoExt.continuous_of_open (η i₀).ker (hopen i₀) ρ₁ ((ρe i₀).comp (η i₀).ker.subtype)
      ((hρc i₀).comp continuous_subtype_val) (fun x => hρ1a x x.2)
  filter_upwards [hev] with j hj
  obtain ⟨ρj, hρja, hρjs, hρjt⟩ := exists_ne_zero_smul_mem_of_mem_span' n (ρe i₀) (ρe j) (η i₀) (η j) t ht (hρs i₀) (hρs j)
    (fun g g0 g1 => htrc i₀ j g g0 g1) hj.1.2.2.1 hj.1.2.2.2 (notB _ hj.1.1) (notB _ hj.1.2.1)
  have hall := GlobalTheory.T.intertwiner_zero_of_quadratic_twists Γ k n (ρe i₀) ρ₁ ρj (η i₀) (η j₁) (η j) hρ1a hρja hρ1s hρjs
    (by
      intro c hc
      apply notB
      rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
      · exact P1.1
      · exact hj.1.1
      · exact hj.2.1
      · exact P1.2.1
      · exact hj.1.2.1
      · exact hj.2.2)
    (by
      intro g g1 gj
      rw [hρ1t g g1, hρjt g gj]
      exact htrc j₁ j g g1 gj)
  intro h
  rw [hall h, hρjt h h.2, hρr j h]
end GlobalTheory.IndexTwoPatch
