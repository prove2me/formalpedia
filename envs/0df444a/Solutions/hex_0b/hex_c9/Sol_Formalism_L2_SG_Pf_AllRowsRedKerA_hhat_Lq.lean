-- Prove2me | solution 1 for Formalism.L2.SG.Pf.AllRowsRedKerA.hhat_Lq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-28T19:42:27.24631+00:00
-- url     : https://prove2.me/submissions/d1c9600c-2e32-49cd-af32-3bf97ead50b1

import Mathlib
import Definitions.hex_1c.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_RedBasicsPf
import Definitions.hex_e7.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_LevelSubgroupCharacterUnitary
import Definitions.hex_af.hex_57.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_AllRowsRedKerA
import Theorems.hex_c7.hex_3e.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hform_smul_left
import Theorems.hex_94.hex_58.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hform_smul_right
import Theorems.hex_5a.hex_72.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_sigO_coe
import Theorems.hex_f4.hex_42.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_hform_wLat0
import Theorems.hex_61.hex_62.Thm_Formalism_L2_SG_Pf_AllRowsRedKerA_iE_int
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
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
attribute [local simp] Formalism.HC.Frame.iotaInv_iota
attribute [local simp] Formalism.HC.Frame.iota_iotaInv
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
noncomputable section
open NumberField IsDedekindDomain Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AllRowsRedKerA
open Formalism.MainNotions.S Formalism.L2.SG.Pf.RowDictPf PIW.AdelClassFin Formalism.L2.SG.Pf.RedBasicsPf Formalism.L2.SG.Pf.unitaryCongruence
variable (I : AutInst)
namespace Formalism.L2.SG.Pf.AllRowsRedKerA
theorem _root_.solution {w : HeightOneSpectrum (𝓞 I.E)} {t β : 𝓞 I.E}
    (hβ : ∀ a ∈ (wc I w).asIdeal, ∃ g, β * a = t * g) {u : Fin I.n → I.E ⊗[I.F] Af I.F} (hu : u ∈ Lq I w)
    {v : Fin I.n → I.E ⊗[I.F] Af I.F} (hv : v ∈ I.Lf) :
    ∃ s ∈ IntAf I.F I.E, iE I β * hhat I u v = iE I t * s := by
  have hincl : ∀ e : I.E, Formalism.UG.sigR I.cm.sig (Af I.F) (Formalism.UG.inclE (F := I.F) (Af I.F) e) =
      Formalism.UG.inclE (F := I.F) (Af I.F) (star e) := by
    intro e
    first
      | rfl
      | simp [Formalism.UG.sigR, Formalism.UG.inclE, Formalism.BasicNotions.CMData.sig]
  have hInt : ∀ s ∈ IntAf I.F I.E, Formalism.UG.sigR I.cm.sig (Af I.F) s ∈ IntAf I.F I.E := by
    have hle : IntAf I.F I.E ≤ (IntAf I.F I.E).comap (Formalism.UG.sigR I.cm.sig (Af I.F)) := by
      show Subring.closure _ ≤ _
      rw [Subring.closure_le]
      rintro _ (⟨⟨x, a, rfl⟩, rfl⟩ | ⟨⟨y, hy⟩, rfl⟩)
      · rw [SetLike.mem_coe, Subring.mem_comap]
        refine Subring.subset_closure (Or.inl ⟨⟨_, sigO I a, rfl⟩, ?_⟩)
        first
          | rfl
          | simp [Formalism.UG.sigR, Formalism.BasicNotions.CMData.sig, sigO_coe]
      · rw [SetLike.mem_coe, Subring.mem_comap]
        refine Subring.subset_closure (Or.inr ⟨⟨y, hy⟩, ?_⟩)
        simp [Formalism.UG.sigR]
    exact fun s hs => hle hs
  have hzl : ∀ z : Fin I.n → I.E ⊗[I.F] Af I.F, hhat I 0 z = 0 := fun z => by simp [hhat, Formalism.UG.hform]
  have hzr : ∀ y : Fin I.n → I.E ⊗[I.F] Af I.F, hhat I y 0 = 0 := fun y => by simp [hhat, Formalism.UG.hform]
  have hal : ∀ y y' z : Fin I.n → I.E ⊗[I.F] Af I.F, hhat I (y + y') z = hhat I y z + hhat I y' z :=
    fun y y' z => by simp only [hhat, Formalism.UG.hform, Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib]
  have har : ∀ y z z' : Fin I.n → I.E ⊗[I.F] Af I.F, hhat I y (z + z') = hhat I y z + hhat I y z' :=
    fun y z z' => by simp only [hhat, Formalism.UG.hform, Pi.add_apply, mul_add, Finset.sum_add_distrib]
  have hsl : ∀ (r : IntAf I.F I.E) (y z : Fin I.n → I.E ⊗[I.F] Af I.F),
      hhat I (r • y) z = Formalism.UG.sigR I.cm.sig (Af I.F) r * hhat I y z := by
    intro r y z
    show Formalism.UG.hform _ _ ((r : I.E ⊗[I.F] Af I.F) • y) z = _ * Formalism.UG.hform _ _ y z
    exact hform_smul_left _ _ _ _ _
  have hsr : ∀ (r : IntAf I.F I.E) (y z : Fin I.n → I.E ⊗[I.F] Af I.F),
      hhat I y (r • z) = r * hhat I y z := by
    intro r y z
    show Formalism.UG.hform _ _ y ((r : I.E ⊗[I.F] Af I.F) • z) = _ * Formalism.UG.hform _ _ y z
    exact hform_smul_right _ _ _ _ _
  have Q0 : ∃ s ∈ IntAf I.F I.E, iE I β * 0 = iE I t * s := ⟨0, zero_mem _, by simp⟩
  have Qadd : ∀ a b, (∃ s ∈ IntAf I.F I.E, iE I β * a = iE I t * s) →
      (∃ s ∈ IntAf I.F I.E, iE I β * b = iE I t * s) → ∃ s ∈ IntAf I.F I.E, iE I β * (a + b) = iE I t * s := by
    rintro a b ⟨s1, h1, e1⟩ ⟨s2, h2, e2⟩
    exact ⟨s1 + s2, add_mem h1 h2, by rw [mul_add, e1, e2, mul_add]⟩
  have Qmul : ∀ r ∈ IntAf I.F I.E, ∀ a, (∃ s ∈ IntAf I.F I.E, iE I β * a = iE I t * s) →
      ∃ s ∈ IntAf I.F I.E, iE I β * (r * a) = iE I t * s := by
    rintro r hr a ⟨s, hs, e⟩
    exact ⟨r * s, mul_mem hr hs, by rw [mul_left_comm, e, mul_left_comm]⟩
  have Qgen : ∀ x ∈ wLat0 I w, ∀ y ∈ I.L, ∃ s ∈ IntAf I.F I.E,
      iE I β * hhat I (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x i))
        (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (y i)) = iE I t * s := by
    intro x hx y hy
    obtain ⟨c, hc, hcv⟩ := hform_wLat0 I hx hy
    obtain ⟨g, hg⟩ := hβ c hc
    have e : hhat I (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (x i))
        (fun i => Formalism.UG.inclE (F := I.F) (Af I.F) (y i)) =
        Formalism.UG.inclE (F := I.F) (Af I.F) (Formalism.UG.hform (starRingEnd I.E) I.J x y) := by
      simp only [hhat, Formalism.UG.hform, map_sum, map_mul, Matrix.map_apply, hincl, starRingEnd_apply]
    refine ⟨iE I g, iE_int I g, ?_⟩
    rw [e, hcv]
    show Formalism.UG.inclE (F := I.F) (Af I.F) (β : I.E) * Formalism.UG.inclE (F := I.F) (Af I.F) (c : I.E) =
      Formalism.UG.inclE (F := I.F) (Af I.F) (t : I.E) * Formalism.UG.inclE (F := I.F) (Af I.F) (g : I.E)
    rw [← map_mul (Formalism.UG.inclE (F := I.F) (Af I.F)), ← map_mul (Formalism.UG.inclE (F := I.F) (Af I.F))]
    have h2 := congrArg (algebraMap (𝓞 I.E) I.E) hg
    rw [map_mul, map_mul] at h2
    exact congrArg (Formalism.UG.inclE (F := I.F) (Af I.F)) h2
  unfold Lq lamAf at hu
  unfold AutInst.Lf lamAf at hv
  induction hu using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨x, hx⟩, rfl⟩ := hz
    induction hv using Submodule.span_induction with
    | mem z' hz' =>
      obtain ⟨⟨y, hy⟩, rfl⟩ := hz'
      exact Qgen x hx y hy
    | zero => rw [hzr]; exact Q0
    | add a b _ _ ha hb => rw [har]; exact Qadd _ _ ha hb
    | smul r a _ ha => rw [hsr]; exact Qmul _ r.2 _ ha
  | zero => rw [hzl]; exact Q0
  | add a b _ _ ha hb => rw [hal]; exact Qadd _ _ ha hb
  | smul r a _ ha => rw [hsl]; exact Qmul _ (hInt _ r.2) _ ha
end Formalism.L2.SG.Pf.AllRowsRedKerA
