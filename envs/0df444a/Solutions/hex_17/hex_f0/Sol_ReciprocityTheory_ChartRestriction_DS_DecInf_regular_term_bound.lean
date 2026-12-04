-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.DS.DecInf.regular_term_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T08:45:44.846489+00:00
-- url     : https://prove2.me/submissions/5bfcd1f1-4235-4859-8599-c5ae933caab7

import Definitions.hex_63.hex_c8.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_ProjectionSquareIntegrable
import Definitions.hex_88.hex_02.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_PsiForPosGelfand
import Definitions.hex_b9.hex_40.Def_ReciprocityTheory_ReductiveGroups_DiscreteSeries_InfinitesimalDecay_SquareIntegrableGeneratedVectors
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_eb.hex_54.Thm_PI_WeylForKWork_DimensionInduction_Good_inner
import Theorems.hex_40.hex_46.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_nonneg
import Theorems.hex_7c.hex_db.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NE_q_le
import Theorems.hex_b0.hex_3d.Thm_ReciprocityTheory_ChartRestriction_DS_DecInf_NT_single
import Theorems.hex_3f.hex_5b.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensOp_apply
import Theorems.hex_0b.hex_3a.Thm_ReciprocityTheory_ChartRestriction_DS_HW_tensTau_coe
import Theorems.hex_22.hex_89.Thm_ReciprocityTheory_ChartRestriction_DS_Hlam_nontrivial
import Theorems.hex_72.hex_be.Thm_ReciprocityTheory_ChartRestriction_DS_cc_gk
import Theorems.hex_1c.hex_ce.Thm_ReciprocityTheory_ChartRestriction_DS_form_cc
import Theorems.hex_b8.hex_f6.Thm_ReciprocityTheory_ChartRestriction_DS_prFst_apply
import Theorems.hex_93.hex_2f.Thm_ReciprocityTheory_ChartRestriction_DS_prSnd_apply
import Theorems.hex_11.hex_5a.Thm_ReciprocityTheory_ChartRestriction_DS_tensSub_stable
import Theorems.hex_9e.hex_09.Thm_ReciprocityTheory_ChartRestriction_DS_tset_mem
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
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensOp_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.HW.tensTau_coe
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prFst_apply
attribute [local simp] ReciprocityTheory.ChartRestriction.DS.prSnd_apply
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
set_option autoImplicit false
noncomputable section
open Finset MeasureTheory
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.DS ReciprocityTheory.ChartRestriction.DS.DecInf
variable {n : ℕ}
namespace ReciprocityTheory.ChartRestriction.DS.DecInf
theorem _root_.solution {ε : Fin n → Bool} {lam : Fin n → ℝ} {T : S7.KType ε (lowK ε lam)}
    {Ψ : Matrix (Fin n) (Fin n) ℂ → (T.V →L[ℂ] T.V)} {v₀ : T.V}
    (hP : IsPsiFor ε lam T Ψ) (hv₀ : v₀ ≠ 0) (hstd : StdGap ε lam) {h : ℝ} (hh : GapAtLeast ε lam h)
    (hth : thrStar ε < h) (hpos : ∀ X, inP ε X → (Ψ (NormedSpace.exp X)).IsPositive)
    (hW : ∀ v ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀), ∀ w ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀),
        MemLp (fun g : Formalism.REAL.UJ ε => ((Real.sqrt (S7.hs (Formalism.MainNotions.S.umat g)) : ℝ) : ℂ) *
          inner ℂ ((w : smD ε (rreg ε)) : L2 ε) (rreg ε (Formalism.MainNotions.S.umat g) ((v : smD ε (rreg ε)) : L2 ε))) 2
          (Formalism.REAL.muG ε))
    (hG : HasGelfandChar (smE ε (rreg ε)) lam (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)))
    (s : Fin n) {P : Module.End ℂ (Fin n → smD ε (rreg ε))}
    (hPG : IsGKEndo false ε (rreg ε) (smE ε (rreg ε)) (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)) P)
    (hPz : ∀ f ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)),
      eeF false (smE ε (rreg ε)) (P f) = poleF false lam s • P f)
    (hP1 : ∀ f ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)),
      eeF false (smE ε (rreg ε)) f = poleF false lam s • f → P f = f)
    (hP0 : ∀ f ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)), ∀ z' : ℂ, z' ≠ poleF false lam s →
      eeF false (smE ε (rreg ε)) f = z' • f → P f = 0)
    (hPN : ∀ j : ℕ, ∃ C : ℝ, ∀ f ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)),
      NT (smE ε (rreg ε)) j (P f) ≤ C * NT (smE ε (rreg ε)) (j + (n - 1)) f)
    {T' : S7.KType ε (lowK ε (shiftF false lam s))}
    {Ψ' : Matrix (Fin n) (Fin n) ℂ → (T'.V →L[ℂ] T'.V)}
    (hok : ReciprocityTheory.ChartRestriction.DS.cns_Ok ε (shiftF false lam s) T' Ψ') (m : ℕ) (IH : PmProp ε m T' Ψ' T'.w) :
    ∃ C : ℝ, ∀ x ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀), ∀ y ∈ genSub (smE ε (rreg ε)) (datumV ε Ψ v₀),
      ∀ g ∈ UJset ε, ∀ a b : Fin n, ∀ idx : Fin m → Fin n × Fin n,
        ‖∑ c, (if ε c then (1 : ℂ) else -1) *
            inner ℂ ((((Pi.single a y : Fin n → smD ε (rreg ε)) c) : smD ε (rreg ε)) : L2 ε)
            (tensGrp false (rreg ε) g (fun d => ((P (Pi.single b x) d : smD ε (rreg ε)) : L2 ε)) c)‖ *
          ∏ t, ‖g (idx t).1 (idx t).2‖ ≤
        C * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) x * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) y := by
  obtain ⟨⟨h', hh', hth'⟩, hgap', hP', hv', hpos', hW', hG'⟩ := hok
  have := Hlam_nontrivial hstd hP hv₀
  have := Hlam_nontrivial hgap' hP' hv'
  obtain ⟨w, hw⟩ := exists_ne (0 : Hlam ε Ψ v₀)
  obtain ⟨w', hw'⟩ := exists_ne (0 : Hlam ε Ψ' T'.w)
  obtain ⟨⟨ι, hι, hιe, hιs⟩, -⟩ := cc_gk false hstd hP hv₀ hgap' hP' hv' hh hth hh' hth' hpos hpos' hW hW' hG hG'
    s rfl hw hw'
  obtain ⟨ka, q, hka, -, hqm, hT2, hT3, hT1⟩ :=
    form_cc false hstd hP hv₀ hgap' hP' hv' hW s hι hιe hιs hPG hPz hP1 hP0
  obtain ⟨K, hK⟩ := NE_q_le ε (smE ε (rreg ε)) (smE ε (rreg ε)) (tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)))
    (fun a b f hf => tensSub_stable false a b f hf) q P (n - 1) hPN ka hka (fun a b f hf => hT2 a b f hf) hT3
    (m * (n - 1))
  obtain ⟨C', hC'⟩ := IH
  refine ⟨|ka| * max C' 0 * max K 0 * max K 0, fun x hx y hy g hg a b idx => ?_⟩
  have hfx : (Pi.single b x : Fin n → smD ε (rreg ε)) ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)) := by
    rw [tset_mem]; intro c; by_cases hc : c = b
    · subst hc; simpa using hx
    · simp [Pi.single_eq_of_ne hc]
  have hfy : (Pi.single a y : Fin n → smD ε (rreg ε)) ∈ tensSub (genSub (smE ε (rreg ε)) (datumV ε Ψ v₀)) := by
    rw [tset_mem]; intro c; by_cases hc : c = a
    · subst hc; simpa using hy
    · simp [Pi.single_eq_of_ne hc]
  rw [hT1 _ hfx _ hfy g hg]
  have hidx : m * (n - 1) + (n - 1) = (m + 1) * (n - 1) := by ring
  have hX := (hqm _ hfx).1
  have hY := (hqm _ hfy).1
  have h1 := hC' _ hX _ hY g hg idx
  have h2 : NE (smE ε (rreg ε)) (m * (n - 1)) (q (Pi.single b x)) ≤
      max K 0 * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) x := by
    refine (hK _ hfx).trans ?_
    rw [NT_single, hidx]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (NE_nonneg _ _ _)
  have h3 : NE (smE ε (rreg ε)) (m * (n - 1)) (q (Pi.single a y)) ≤
      max K 0 * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) y := by
    refine (hK _ hfy).trans ?_
    rw [NT_single, hidx]
    exact mul_le_mul_of_nonneg_right (le_max_left _ _) (NE_nonneg _ _ _)
  have hA := NE_nonneg (smE ε (rreg ε)) (m * (n - 1)) (q (Pi.single b x))
  have hB := NE_nonneg (smE ε (rreg ε)) (m * (n - 1)) (q (Pi.single a y))
  have hC0 : (0 : ℝ) ≤ max C' 0 := le_max_right _ _
  have hK0 : (0 : ℝ) ≤ max K 0 := le_max_right _ _
  have h4 : C' * NE (smE ε (rreg ε)) (m * (n - 1)) (q (Pi.single b x)) *
      NE (smE ε (rreg ε)) (m * (n - 1)) (q (Pi.single a y)) ≤
      max C' 0 * (max K 0 * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) x) *
        (max K 0 * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) y) := by
    calc _ ≤ max C' 0 * NE (smE ε (rreg ε)) (m * (n - 1)) (q (Pi.single b x)) *
          NE (smE ε (rreg ε)) (m * (n - 1)) (q (Pi.single a y)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_left _ _) hA) hB
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left h2 hC0) h3 hB (mul_nonneg hC0 (mul_nonneg hK0 (NE_nonneg _ _ _)))
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_assoc]
  calc |ka| * (‖inner ℂ ((q (Pi.single a y) : smD ε (rreg ε)) : L2 ε)
          (rreg ε g ((q (Pi.single b x) : smD ε (rreg ε)) : L2 ε))‖ * ∏ t, ‖g (idx t).1 (idx t).2‖)
      ≤ |ka| * (max C' 0 * (max K 0 * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) x) *
        (max K 0 * NE (smE ε (rreg ε)) ((m + 1) * (n - 1)) y)) :=
        mul_le_mul_of_nonneg_left (h1.trans h4) (abs_nonneg _)
    _ = _ := by ring
end ReciprocityTheory.ChartRestriction.DS.DecInf
