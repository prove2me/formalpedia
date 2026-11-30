-- Prove2me | solution 1 for Formalism.L2.GlobalTheoryTheory.LocalLatticeBases.bwA_rowDeg_le
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T19:13:31.675955+00:00
-- url     : https://prove2.me/submissions/324c490d-d13f-4475-81bd-fc731b929449

import Definitions.hex_84.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_LatticeInclusionOfSubIntegral
import Definitions.hex_b4.hex_73.Def_Formalism_GradedWeylDivisibility_FinalD
import Definitions.hex_15.hex_d3.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_BwAValIntegralNonneg
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_18.hex_2b.Thm_Formalism_GradedWeylDivisibility_dualWeylDominanceZ
import Theorems.hex_e5.hex_c4.Thm_Formalism_GradedWeylDivisibility_dualWeylRowStable
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
open Formalism.BasicNotions Formalism.MainNotions.product_first_zeroth_parts Formalism.L2.Forms NumberField
variable (D : D7) (u : D.what₂.Word)
namespace Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
theorem _root_.solution {r n : ℕ} (hn : n ≤ r) (ν : Fin n → ℕ) (hν : Antitone ν)
    (f : MvPolynomial (Fin r × Fin n) ℤ) (hf : f ∈ Formalism.GradedWeylDivisibility.dualWeyl ℤ r n ν)
    (m : Fin r × Fin n →₀ ℕ) (hm : m ∈ f.support) (a : Fin r) :
    Formalism.GradedWeylDivisibility.rowDeg m a ≤ Formalism.GradedWeylDivisibility.rowNu (r := r) ν ⟨0, by have := a.2; omega⟩ := by
  set z : Fin r := ⟨0, by have := a.2; omega⟩ with hz
  set σ : Equiv.Perm (Fin r) := Equiv.swap z a with hσ
  set e : Fin r × Fin n → Fin r × Fin n := fun v => (σ v.1, v.2) with he_def
  have he : Function.Injective e := by
    rintro ⟨x1, x2⟩ ⟨y1, y2⟩ h
    simp only [he_def, Prod.mk.injEq] at h
    exact Prod.ext (σ.injective h.1) h.2
  set g : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun x b => if b = σ x then 1 else 0 with hg_def
  have hg : Formalism.GradedWeylDivisibility.rowAct ℤ (n := n) g = MvPolynomial.rename e := by
    apply MvPolynomial.algHom_ext
    rintro ⟨x1, x2⟩
    simp [Formalism.GradedWeylDivisibility.rowAct, hg_def, he_def, apply_ite MvPolynomial.C, ite_mul, Finset.sum_ite_eq']
  have h1 := Formalism.GradedWeylDivisibility.dualWeylRowStable ℤ r n ν g f hf
  rw [hg] at h1
  have hm' : Finsupp.mapDomain e m ∈ (MvPolynomial.rename e f).support := by
    rw [MvPolynomial.support_rename_of_injective he]; exact Finset.mem_image_of_mem _ hm
  have hd := (Formalism.GradedWeylDivisibility.dualWeylDominanceZ r n ν hn hν _ h1 _ hm').1 1
  have hsum : ∀ h : Fin r → ℕ, (∑ a' : Fin r with a'.val < 1, h a') = h z := by
    intro h
    rw [Finset.sum_filter, Finset.sum_eq_single z]
    · simp [hz]
    · intro b _ hb
      have : ¬ b.val < 1 := fun h' => hb (Fin.ext (by simp [hz]; omega))
      simp [this]
    · simp
  rw [hsum, hsum] at hd
  have hrow : Formalism.GradedWeylDivisibility.rowDeg (Finsupp.mapDomain e m) z = Formalism.GradedWeylDivisibility.rowDeg m a := by
    unfold Formalism.GradedWeylDivisibility.rowDeg
    refine Finset.sum_congr rfl fun s _ => ?_
    have : (z, s) = e (a, s) := by simp [he_def, hσ]
    rw [this, Finsupp.mapDomain_apply he]
  omega
end Formalism.L2.GlobalTheoryTheory.LocalLatticeBases
