-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SobCube.marg_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:21:13.782215+00:00
-- url     : https://prove2.me/submissions/416d011d-b456-4917-816c-274de692692c

import Mathlib
import Definitions.hex_3e.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DwCons
import Definitions.hex_e2.hex_47.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PoincareValueBoundOnCube
import Theorems.hex_47.hex_2b.Thm_GlobalTheory_CompanionTheory_SobCube_Tl_nil
import Theorems.hex_9e.hex_78.Thm_GlobalTheory_CompanionTheory_SobCube_Tl_cons
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_a1.hex_e4.Thm_ReciprocityTheory_Gal_LocalEulerCharAt_restrict
import Theorems.hex_5c.hex_0c.Thm_ReciprocityTheory_Gal_LocalEulerChar_restrict
import Theorems.hex_a4.hex_3e.Thm_ReciprocityTheory_Gal_LocalFinitenessAt_restrict
import Theorems.hex_0f.hex_e4.Thm_ReciprocityTheory_Gal_LocalFiniteness_restrict
import Theorems.hex_90.hex_48.Thm_ReciprocityTheory_Gal_LocalTateDualityAt_restrict
import Theorems.hex_e9.hex_4c.Thm_ReciprocityTheory_Gal_LocalTateDuality_restrict
import Theorems.hex_5d.hex_e8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonalityAt_restrict
import Theorems.hex_16.hex_c8.Thm_ReciprocityTheory_Gal_UnramifiedOrthogonality_restrict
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
open MeasureTheory Matrix Finset
open scoped ContDiff ENNReal
open PositivityTheory.RgTw (Mat G)
open PositivityTheory.RgBcC GlobalTheory.CompanionTheory.SobGL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SobCube
namespace GlobalTheory.CompanionTheory.SobCube
theorem _root_.solution {ι : Type} [Fintype ι] [DecidableEq ι] (ε : ℝ) (c : ℝ≥0∞)
    (Gf : List ι → (ι → ℝ) → ℝ≥0∞) (hm : ∀ L, Measurable (Gf L))
    (K : Set (ι → ℝ))
    (hK : ∀ x ∈ K, ∀ i, ∀ s ∈ Set.Icc (0 : ℝ) ε, Function.update x i s ∈ K)
    (H : ∀ (L : List ι) (i : ι) (x : ι → ℝ), x ∈ K → x i = 0 →
      Gf L x ≤ c * (∫⁻ s in Set.Icc (0 : ℝ) ε, Gf L (Function.update x i s))
        + c * ∫⁻ s in Set.Icc (0 : ℝ) ε, Gf (i :: L) (Function.update x i s))
    (l : List ι) (hl : l.Nodup) :
    ∀ (L : List ι) (x : ι → ℝ), x ∈ K → (∀ i ∈ l, x i = 0) →
      Gf L x ≤ (2 * c) ^ l.length * ∑ M ∈ Tl l,
        (∫⋯∫⁻_l.toFinset, Gf (M ++ L) ∂(fun _ : ι => (volume : Measure ℝ).restrict (Set.Icc 0 ε))) x := by
  induction l with
  | nil =>
    intro L x _ _
    simp [Tl_nil]
  | cons i l ih =>
    intro L x hx hz
    have hil : i ∉ l := (List.nodup_cons.mp hl).1
    have ih' := ih (List.nodup_cons.mp hl).2
    have hiS : i ∉ l.toFinset := by simpa using hil
    set μ : ι → Measure ℝ := fun _ : ι => (volume : Measure ℝ).restrict (Set.Icc 0 ε) with hμ
    set D : ℝ≥0∞ := (2 * c) ^ l.length with hD
    set Q : List ι → ℝ≥0∞ := fun N => (∫⋯∫⁻_insert i l.toFinset, Gf N ∂μ) x with hQ
    have key : ∀ N₀ : List ι,
        (∫⁻ s in Set.Icc (0 : ℝ) ε, Gf N₀ (Function.update x i s)) ≤ D * ∑ M ∈ Tl l, Q (M ++ N₀) := by
      intro N₀
      have hmeas : ∀ M : List ι, Measurable fun s : ℝ =>
          (∫⋯∫⁻_l.toFinset, Gf (M ++ N₀) ∂μ) (Function.update x i s) := fun M =>
        ((hm _).lmarginal μ).comp (measurable_update x)
      calc (∫⁻ s in Set.Icc (0 : ℝ) ε, Gf N₀ (Function.update x i s))
          ≤ ∫⁻ s in Set.Icc (0 : ℝ) ε, D * ∑ M ∈ Tl l,
              (∫⋯∫⁻_l.toFinset, Gf (M ++ N₀) ∂μ) (Function.update x i s) := by
            refine setLIntegral_mono' measurableSet_Icc ?_
            intro s hs
            refine ih' N₀ _ (hK x hx i s hs) ?_
            intro j hj
            have hji : j ≠ i := fun e => hil (e ▸ hj)
            rw [Function.update_of_ne hji]
            exact hz j (List.mem_cons_of_mem _ hj)
        _ = D * ∑ M ∈ Tl l, Q (M ++ N₀) := by
            rw [lintegral_const_mul _ (Finset.measurable_sum _ fun M _ => hmeas M),
              lintegral_finsetSum _ fun M _ => hmeas M]
            congr 1
            refine Finset.sum_congr rfl fun M _ => ?_
            simp only [hQ]
            rw [lmarginal_insert _ (hm _) hiS]
    have hsum1 : ∑ M ∈ Tl l, Q (M ++ L) ≤ ∑ N ∈ Tl (i :: l), Q (N ++ L) := by
      refine Finset.sum_le_sum_of_subset ?_
      intro M hM
      simp only [Tl_cons, Finset.mem_union]
      exact Or.inl hM
    have hsum2 : ∑ M ∈ Tl l, Q (M ++ i :: L) ≤ ∑ N ∈ Tl (i :: l), Q (N ++ L) := by
      have hinj : Set.InjOn (fun M : List ι => M ++ [i]) (Tl l : Set (List ι)) :=
        fun a _ b _ hab => List.append_cancel_right hab
      have himg : ∑ M ∈ Tl l, Q (M ++ i :: L) = ∑ N ∈ (Tl l).image (fun M => M ++ [i]), Q (N ++ L) := by
        rw [Finset.sum_image hinj]
        refine Finset.sum_congr rfl fun M _ => ?_
        simp
      rw [himg]
      refine Finset.sum_le_sum_of_subset ?_
      intro M hM
      simp only [Tl_cons, Finset.mem_union]
      exact Or.inr hM
    have hx0 : x i = 0 := hz i List.mem_cons_self
    calc Gf L x ≤ c * (∫⁻ s in Set.Icc (0 : ℝ) ε, Gf L (Function.update x i s))
          + c * ∫⁻ s in Set.Icc (0 : ℝ) ε, Gf (i :: L) (Function.update x i s) := H L i x hx hx0
      _ ≤ c * (D * ∑ N ∈ Tl (i :: l), Q (N ++ L)) + c * (D * ∑ N ∈ Tl (i :: l), Q (N ++ L)) := by
          gcongr
          · exact (key L).trans (by gcongr)
          · exact (key (i :: L)).trans (by gcongr)
      _ = (2 * c) ^ (i :: l).length * ∑ N ∈ Tl (i :: l), Q (N ++ L) := by
          simp only [List.length_cons, pow_succ, hD]
          ring
      _ = _ := by
          simp only [hQ, List.toFinset_cons]
end GlobalTheory.CompanionTheory.SobCube
