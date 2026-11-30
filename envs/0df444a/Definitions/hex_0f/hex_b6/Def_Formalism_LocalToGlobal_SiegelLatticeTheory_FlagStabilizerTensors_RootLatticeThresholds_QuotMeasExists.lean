-- Prove2me | Definitions.hex_0f.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
-- name    : Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_RootLatticeThresholds_QuotMeasExists
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-28T03:35:31.935266+00:00
-- url     : https://prove2.me/theorems/0fb6ca45-b1c7-43f3-8c8f-5beb5a70c2d2
-- title:
--   Quot Meas Exists
-- statement:
--   Definitions and structural lemmas for Quot Meas Exists, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/FlagStabilizerTensors/RootLatticeThresholds/QuotMeasExists.lean

import Mathlib
import Definitions.hex_01.hex_eb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirReductionTheory_OneParameterDerivatives_WeilIndicatorMeasures_MeasurableUnitMulIndicator
import Definitions.hex_62.hex_3f.Def_Formalism_PeriodIntegrals_QuotInv
import Definitions.hex_54.hex_76.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_QuotSetU
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
import Theorems.hex_05.hex_e2.Thm_Formalism_GradedWeylDivisibility_rowDivL_apply
import Theorems.hex_56.hex_7a.Thm_Formalism_HC_Frame_iotaInv_iota
import Theorems.hex_a9.hex_63.Thm_Formalism_HC_Frame_iota_iotaInv
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
import Theorems.hex_af.hex_2f.Thm_PI_QuotSetU_UnitaryGroupMassFormula_ModW_isClosedEmbedding_val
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
open MeasureTheory Topology
open scoped ENNReal
noncomputable section
set_option linter.unusedVariables false
namespace Formalism.L2.SG.Pf.QuotMeasExists
variable {m : ℕ}
def Gt (G : Set (Matrix (Fin m) (Fin m) ℂ)) : Type := {x : PI.MtM m // Matrix.of x ∈ G}
section Grp
variable (G : Set (Matrix (Fin m) (Fin m) ℂ)) [hG : Fact (PI.IsMatGroup G)]
theorem inv_mul_of {a : Matrix (Fin m) (Fin m) ℂ} (ha : a ∈ G) : a⁻¹ * a = 1 := by
  exact Matrix.nonsing_inv_mul a (Matrix.isUnit_det_of_right_inverse (hG.out.2.2.2 a ha).2)
instance : TopologicalSpace (Gt G) := inferInstanceAs (TopologicalSpace {x : PI.MtM m // Matrix.of x ∈ G})
instance : MeasurableSpace (Gt G) := inferInstanceAs (MeasurableSpace {x : PI.MtM m // Matrix.of x ∈ G})
instance : BorelSpace (Gt G) := inferInstanceAs (BorelSpace {x : PI.MtM m // Matrix.of x ∈ G})
instance : T2Space (Gt G) := inferInstanceAs (T2Space {x : PI.MtM m // Matrix.of x ∈ G})
instance : SecondCountableTopology (Gt G) :=
  inferInstanceAs (SecondCountableTopology {x : PI.MtM m // Matrix.of x ∈ G})
def mat (a : Gt G) : Matrix (Fin m) (Fin m) ℂ := Matrix.of a.1
theorem mat_mem (a : Gt G) : mat G a ∈ G := by
  exact a.2
def mk (M : Matrix (Fin m) (Fin m) ℂ) (h : M ∈ G) : Gt G := ⟨Matrix.of.symm M, by simpa using h⟩
@[simp] theorem mat_mk (M : Matrix (Fin m) (Fin m) ℂ) (h : M ∈ G) : mat G (mk G M h) = M := by
  rfl
theorem ext_mat {a b : Gt G} (h : mat G a = mat G b) : a = b := by
  exact Subtype.ext (Matrix.of.injective h)
instance : Mul (Gt G) := ⟨fun a b => mk G (mat G a * mat G b) (hG.out.2.2.1 _ (mat_mem G a) _ (mat_mem G b))⟩
instance : One (Gt G) := ⟨mk G 1 hG.out.2.1⟩
instance : Inv (Gt G) := ⟨fun a => mk G (mat G a)⁻¹ (hG.out.2.2.2 _ (mat_mem G a)).1⟩
@[simp] theorem mat_mul (a b : Gt G) : mat G (a * b) = mat G a * mat G b := by
  rfl
@[simp] theorem mat_one : mat G (1 : Gt G) = 1 := by
  rfl
@[simp] theorem mat_inv (a : Gt G) : mat G a⁻¹ = (mat G a)⁻¹ := by
  rfl
instance : Group (Gt G) :=
  Group.ofLeftAxioms (fun a b c => ext_mat G (by simp [Matrix.mul_assoc]))
    (fun a => ext_mat G (by simp)) (fun a => ext_mat G (by simp [inv_mul_of G (mat_mem G a)]))
theorem continuous_mat : Continuous (mat G) := by
  exact continuous_subtype_val
theorem isClosed_set : IsClosed {x : PI.MtM m | Matrix.of x ∈ G} := by
  show IsClosed (Matrix.of ⁻¹' G)
  exact hG.out.1.preimage (by exact continuous_id)
theorem isClosedEmbedding_val : IsClosedEmbedding (Subtype.val : Gt G → PI.MtM m) := by
  exact (isClosed_set G).isClosedEmbedding_subtypeVal
instance : LocallyCompactSpace (Gt G) := (isClosedEmbedding_val G).locallyCompactSpace
theorem continuous_mk {X : Type*} [TopologicalSpace X] {f : X → Matrix (Fin m) (Fin m) ℂ}
    (hf : Continuous fun x => (Matrix.of.symm (f x) : PI.MtM m)) (h : ∀ x, f x ∈ G) :
    Continuous fun x => mk G (f x) (h x) := by
  exact hf.subtype_mk _
theorem det_ne (a : Gt G) : (mat G a).det ≠ 0 := by
  exact Matrix.det_ne_zero_of_left_inverse (inv_mul_of G (mat_mem G a))
instance : IsTopologicalGroup (Gt G) where
  continuous_mul := by
    refine continuous_mk G (f := fun p : Gt G × Gt G => mat G p.1 * mat G p.2) ?_ _
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.of_symm_apply, Matrix.mul_apply]
    exact continuous_finsetSum _ fun l _ =>
      (((continuous_apply l).comp ((continuous_apply i).comp ((continuous_mat G).comp continuous_fst)))).mul
        ((continuous_apply j).comp ((continuous_apply l).comp ((continuous_mat G).comp continuous_snd)))
  continuous_inv := by
    refine continuous_mk G (f := fun a : Gt G => (mat G a)⁻¹) ?_ _
    have e : (fun a : Gt G => (Matrix.of.symm ((mat G a)⁻¹) : PI.MtM m)) =
        fun a => Matrix.of.symm (((mat G a).det)⁻¹ • (mat G a).adjugate) := by
      funext a; rw [Matrix.inv_def, Ring.inverse_eq_inv']
    rw [e]
    have hd : Continuous fun a : Gt G => ((mat G a).det)⁻¹ :=
      ((continuous_mat G).matrix_det).inv₀ (det_ne G)
    have ha : Continuous fun a : Gt G => (mat G a).adjugate := (continuous_mat G).matrix_adjugate
    refine continuous_pi fun i => continuous_pi fun j => ?_
    simp only [Matrix.of_symm_apply, Matrix.smul_apply, smul_eq_mul]
    exact hd.mul ((continuous_apply j).comp ((continuous_apply i).comp ha))
end Grp
section Sub
variable (G S : Set (Matrix (Fin m) (Fin m) ℂ)) [hG : Fact (PI.IsMatGroup G)]
def Hs (hS : PI.IsMatGroup S) (hSG : S ⊆ G) : Subgroup (Gt G) where
  carrier := {a | mat G a ∈ S}
  mul_mem' := fun {a b} ha hb => by
    show mat G (a * b) ∈ S
    rw [mat_mul]; exact hS.2.2.1 _ ha _ hb
  one_mem' := by show mat G 1 ∈ S; rw [mat_one]; exact hS.2.1
  inv_mem' := fun {a} ha => by
    show mat G a⁻¹ ∈ S
    rw [mat_inv]; exact (hS.2.2.2 _ ha).1
end Sub
section Main
variable {G S : Set (Matrix (Fin m) (Fin m) ℂ)}
end Main
end Formalism.L2.SG.Pf.QuotMeasExists


