-- Prove2me | solution 2 for Formalism.L2.Col.vb_mem_locP_BvLat_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-07T21:44:28.403569+00:00
-- url     : https://prove2.me/submissions/0882595b-0829-4d45-9b8f-8b7770f6d872

import Definitions.hex_22.hex_10.Def_Formalism_LocalToGlobal_Columns_TiedValBwG
import Definitions.hex_28.hex_ac.Def_Formalism_LocalToGlobal_Columns_BtExistsSmulLeOfFg
import Definitions.hex_d7.hex_87.Def_Formalism_LocalToGlobal_Columns_TiedValBwL
import Theorems.hex_de.hex_1c.Thm_Formalism_L2_Col_vb_sup_le_LshKer
import Theorems.hex_d6.hex_ef.Thm_Formalism_L2_Col_vb_LshKer_le_at
import Theorems.hex_09.hex_9b.Thm_Formalism_L2_Col_vb_sup_lattice
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_ac.hex_5c.Thm_Formalism_HC_HostRaw_jOf_coe
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_34.hex_32.Thm_Formalism_L2_Col_BvLat_eq_BvLatF
import Theorems.hex_a6.hex_8a.Thm_Formalism_L2_Col_Deco_Ok_LshKer_lattice
import Theorems.hex_bb.hex_80.Thm_Formalism_L2_Col_Deco_Ok_Lsh_lattice
import Theorems.hex_33.hex_f4.Thm_Formalism_L2_Col_Fields_Ok_nonempty_Tau
import Theorems.hex_f2.hex_1b.Thm_Formalism_L2_Col_mem_localization_iff_forall_localBasis_of_valuation
import Theorems.hex_b7.hex_a1.Thm_Formalism_L2_Col_moveHyp_of_ok
import Theorems.hex_da.hex_1a.Thm_Formalism_L2_Col_round_locP_congr_fam
import Theorems.hex_17.hex_b9.Thm_Formalism_L2_Col_seenC_iff
import Theorems.hex_30.hex_3b.Thm_Formalism_L2_Col_sepElt_of_ok
import Theorems.hex_98.hex_3b.Thm_Formalism_L2_Col_tauOfC_spec
import Theorems.hex_15.hex_b4.Thm_Formalism_L2_Col_vl_resChar_mem
import Theorems.hex_a8.hex_8a.Thm_Formalism_L2_GlobalTheoryTheory_LocalLatticeBases_LocB_exists_isLocBasis
import Theorems.hex_a1.hex_e4.Thm_Formalism_L2_Host_algC_coe
import Theorems.hex_27.hex_00.Thm_Formalism_L2_Host_jOf_coe
import Theorems.hex_33.hex_e0.Thm_Formalism_L2_Host_restr_apply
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
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
attribute [local simp] Formalism.HC.HostRaw.jOf_coe
attribute [local simp] Formalism.L2.Host.algC_coe
attribute [local simp] Formalism.L2.Host.jOf_coe
attribute [local simp] Formalism.L2.Host.restr_apply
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
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ)
  (Pl : Rows.Places X.K) (pw : Pl.Pl → HeightOneSpectrum (𝓞 X.K))
  (hval : ∀ w (x : X.K), x ≠ 0 → Pl.val w x = ((vAdd (pw w) x : ℤ) : WithTop ℤ))
include hval hPr
open Classical
namespace Formalism.L2.Col
theorem _root_.solution (u : Pr.Word) (j : ℕ) (lam' : X.Tau → DomWeight (R.N j))
    (hn : ∀ τ, (W.lamTrue u j τ).natW = (lam' τ).natW) (w : Pl.Pl) (hw : Pl.resChar w = Pr.T u) (hs : seenC Pr u (pw w))
    (v : {P // P ∈ Pr.vT u}) (d : ColDeco X Pr u (R.N j)) (F : VV X.K (W.lamTrue u j)) :
    haveI := hX.nonempty_Tau
    F ∈ localization₂ (pw w).asIdeal (BvLat W u j v d) ↔
      ∀ B B' : GL (Fin (R.N j)) X.E, IsLocBasis (Pr.T u) (d.1.Lsh : Set (Fin (R.N j) → X.E)) B →
        IsLocBasis (Pr.T u) ((d.1.L ⊔ v.1.asIdeal • d.1.Lsh : Submodule (𝓞 X.E) (Fin (R.N j) → X.E)) : Set (Fin (R.N j) → X.E)) B' →
        ∃ P ∈ vlIntSpan σ₀ Pl w lam', evV X.emb (1 : Matrix (Fin (R.N j)) (Fin (R.N j)) X.E) (W.lamTrue u j) σ₀ F =
          fnOf _ (shiftOf (W.lamTrue u j))
            (fun τ => @ite _ (τ = tauOfC (pw w) v.1) (Classical.propDecidable _)
              (atInf (embAt σ₀ X.emb) ((B'⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)
              (atInf (embAt σ₀ X.emb) ((B⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)) P := by
  have := hX.nonempty_Tau
  have ha := sepElt_of_ok hPr u
  have hT : (Pr.T u : 𝓞 X.K) ∈ (pw w).asIdeal := hw ▸ vl_resChar_mem Pl pw hval w
  set τ₀ := tauOfC (pw w) v.1 with hτ₀

  have hsee : pullW τ₀ (pw w) = v.1 := by
    rcases tauOfC_spec hX hPr u (pw w) hT v with h | h
    · exact h
    · exact absurd h ((moveHyp_of_ok hPr u v).st ⟨pullW τ₀ (pw w), (seenC_iff hPr u (pw w)).1 hs τ₀⟩)
  let M : X.Tau → Submodule (𝓞 X.E) (Fin (R.N j) → X.E) := fun τ => if τ = τ₀ then d.1.L ⊔ v.1.asIdeal • d.1.Lsh else d.1.Lsh
  have hM : ∀ τ, Submodule.IsLattice X.E (M τ) := by
    intro τ
    by_cases hτ : τ = τ₀
    · simp only [M, if_pos hτ]; exact vb_sup_lattice d.2 v
    · simp only [M, if_neg hτ]; exact d.2.Lsh_lattice
  have e1 : localization₂ (pw w).asIdeal (BvLat W u j v d) =
      localization₂ (pw w).asIdeal (delK (W.lamTrue u j) fun τ => dualFr (tauLat X.emb τ (M τ))) := by
    rw [BvLat_eq_BvLatF W hX hPr u j hs v d]
    unfold BvLatF
    refine round_locP_congr_fam X.emb (W.lamTrue u j) (pw w) (fun τ => ?_) hM (fun τ => ?_)
    · by_cases hτ : τ = τ₀
      · rw [if_pos hτ]; exact d.2.LshKer_lattice ha v
      · rw [if_neg hτ]; exact d.2.Lsh_lattice
    · by_cases hτ : τ = τ₀
      · have hτ' : τ = tauOfC (pw w) v.1 := hτ
        simp only [M, if_pos hτ]
        rw [if_pos hτ']
        subst hτ
        constructor
        · intro x hx
          obtain ⟨s, hs', hsx⟩ := vb_LshKer_le_at d.2 ha v hx
          refine ⟨s, ?_, hsx⟩
          intro h
          apply hs'
          rw [← hsee]
          exact h
        · intro x hx
          exact ⟨1, by rw [map_one]; exact one_notMem (pw w), by rw [one_smul]; exact vb_sup_le_LshKer d.2 ha v hx⟩
      · have hτ' : ¬ τ = tauOfC (pw w) v.1 := hτ
        simp only [M, if_neg hτ]
        rw [if_neg hτ']
        exact ⟨fun x hx => ⟨1, by rw [map_one]; exact one_notMem (pw w), by rwa [one_smul]⟩,
          fun x hx => ⟨1, by rw [map_one]; exact one_notMem (pw w), by rwa [one_smul]⟩⟩
  rw [e1]
  have key : ∀ B B' : GL (Fin (R.N j)) X.E, IsLocBasis (Pr.T u) (d.1.Lsh : Set (Fin (R.N j) → X.E)) B →
      IsLocBasis (Pr.T u) ((d.1.L ⊔ v.1.asIdeal • d.1.Lsh : Submodule (𝓞 X.E) (Fin (R.N j) → X.E)) : Set (Fin (R.N j) → X.E)) B' →
      (F ∈ localization₂ (pw w).asIdeal (delK (W.lamTrue u j) fun τ => dualFr (tauLat X.emb τ (M τ))) ↔
        ∃ P ∈ vlIntSpan σ₀ Pl w lam', evV X.emb (1 : Matrix (Fin (R.N j)) (Fin (R.N j)) X.E) (W.lamTrue u j) σ₀ F =
          fnOf _ (shiftOf (W.lamTrue u j))
            (fun τ => @ite _ (τ = τ₀) (Classical.propDecidable _)
              (atInf (embAt σ₀ X.emb) ((B'⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)
              (atInf (embAt σ₀ X.emb) ((B⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)) P) := by
    intro B B' hB hB'
    have h := mem_localization_iff_forall_localBasis_of_valuation Pl pw hval X.emb σ₀ w (1 : Matrix (Fin (R.N j)) (Fin (R.N j)) X.E) (W.lamTrue u j) lam' hn M hM F
      (fun τ => if τ = τ₀ then B' else B) (fun τ => by
        rw [hw]
        by_cases hτ : τ = τ₀
        · simp only [M, if_pos hτ]; exact hB'
        · simp only [M, if_neg hτ]; exact hB)
    have e2 : (fun τ => atInf (embAt σ₀ X.emb) ((((if τ = τ₀ then B' else B) : GL (Fin (R.N j)) X.E)⁻¹ : GL (Fin (R.N j)) X.E) :
        Matrix (Fin (R.N j)) (Fin (R.N j)) X.E) τ) =
        fun τ => @ite _ (τ = τ₀) (Classical.propDecidable _)
          (atInf (embAt σ₀ X.emb) ((B'⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ)
          (atInf (embAt σ₀ X.emb) ((B⁻¹ : GL (Fin (R.N j)) X.E) : Matrix _ _ X.E) τ) := by
      funext τ
      by_cases hτ : τ = τ₀
      · rw [if_pos hτ, if_pos hτ]
      · rw [if_neg hτ, if_neg hτ]
    rw [e2] at h
    exact h
  constructor
  · intro h B B' hB hB'
    exact (key B B' hB hB').1 h
  · intro h
    have : Fact (Pr.T u).Prime := ⟨hPr.T_prime u⟩
    obtain ⟨B, hB⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_isLocBasis (Pr.T u) X.E d.1.Lsh d.2.Lsh_lattice.fg d.2.Lsh_lattice.span_eq_top
    obtain ⟨B', hB'⟩ := Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.LocB.exists_isLocBasis (Pr.T u) X.E _ (vb_sup_lattice d.2 v).fg
      (vb_sup_lattice d.2 v).span_eq_top
    exact (key B B' hB hB').2 (h B B' hB hB')
end Formalism.L2.Col
