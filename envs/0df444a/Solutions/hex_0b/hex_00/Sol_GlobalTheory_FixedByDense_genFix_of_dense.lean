-- Prove2me | solution 1 for GlobalTheory.FixedByDense.genFix_of_dense
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T00:57:23.598318+00:00
-- url     : https://prove2.me/submissions/d2425c92-d28d-485b-863f-5fcab99b3d66

import Mathlib
import Definitions.hex_14.hex_27.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsGenerators
import Definitions.hex_af.hex_f3.Def_Formalism_SharpRestriction_LevelLetterCocycles_InvariantsIsoOfGenerators
import Definitions.hex_c5.hex_da.Def_Formalism_SharpRestriction_LevelLetterCocycles_ZlWCbInjective
import Definitions.hex_4a.hex_3f.Def_Formalism_SharpRestriction_LevelLetterCocycles_NormLtOneIffToZMod
import Definitions.hex_5d.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_InvariantsStatementHolds
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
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
open GlobalTheory GlobalTheory.FixedByDense
open Formalism.MainNotions Formalism.MainNotions.InvariantsGenerators Formalism.MainNotions.InvariantsGenerators.InvariantsFromGenerators
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.tableLineDegreeTwo Formalism.MainNotions.LocalSituation TensorProduct
namespace GlobalTheory.FixedByDense
theorem _root_.solution (S : Sit) (hT2 : ∀ T : LocLat S.G S.Qp S.LL S.O, T2Space T.V)
    (hd : Dense (PGen S)) : GenFix S := by
  intro T t hK hΔ h1 g
  have hact : ∀ g : S.G, T.actT g t = t ↔ T.ρ g (t : T.V) = t := fun g =>
    ⟨fun h => congrArg Subtype.val h, fun h => Subtype.ext h⟩
  let St : Subgroup S.G :=
    { carrier := {g | T.ρ g (t : T.V) = t}
      mul_mem' := fun {a b} ha hb => by
        simp only [Set.mem_setOf_eq, map_mul, Module.End.mul_apply] at *
        rw [hb, ha]
      one_mem' := by simp
      inv_mem' := fun {a} ha => by
        change T.ρ a (t : T.V) = t at ha
        change T.ρ a⁻¹ (t : T.V) = t
        calc T.ρ a⁻¹ (t : T.V) = T.ρ a⁻¹ (T.ρ a (t : T.V)) := by rw [ha]
          _ = t := by rw [← Module.End.mul_apply, ← map_mul, inv_mul_cancel, map_one, Module.End.one_apply] }
  have hmem : ∀ g, g ∈ St ↔ T.ρ g (t : T.V) = t := fun g => Iff.rfl
  have hmap : Subgroup.closure (insert S.W.gamK (S.W.DelF : Set S.W.Gam)) ≤ St.map S.W.resΓ := by
    rw [Subgroup.closure_le]
    rintro x (rfl | hx)
    · obtain ⟨g, hg⟩ := S.W.resΓ_onto S.W.gamK
      exact ⟨g, (hmem g).2 ((hact g).1 (hK g hg)), hg⟩
    · obtain ⟨g, hg⟩ := S.W.resΓ_onto x
      exact ⟨g, (hmem g).2 ((hact g).1 (hΔ g (hg ▸ hx))), hg⟩
  have hP : PGen S ⊆ (St : Set S.G) := by
    intro g hg
    obtain ⟨h, hh, he⟩ := hmap hg
    have hk : h⁻¹ * g ∈ St := (hmem _).2 ((hact _).1 (h1 _ (by rw [map_mul, map_inv, he, inv_mul_cancel])))
    have := St.mul_mem hh hk
    rwa [mul_inv_cancel_left] at this
  have hcl : IsClosed (St : Set S.G) := isClosed_eq (T.cont (t : T.V)) continuous_const
  have hall : (Set.univ : Set S.G) ⊆ St := by
    rw [← hd.closure_eq]
    exact closure_minimal hP hcl
  exact (hact g).2 (hall (Set.mem_univ g))
end GlobalTheory.FixedByDense
