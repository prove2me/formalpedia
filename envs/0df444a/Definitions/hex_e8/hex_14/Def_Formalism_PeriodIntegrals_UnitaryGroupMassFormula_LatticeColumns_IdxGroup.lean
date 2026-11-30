-- Prove2me | Definitions.hex_e8.hex_14.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
-- name    : Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_IdxGroup
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T13:06:15.516543+00:00
-- url     : https://prove2.me/theorems/e814304f-5cb8-5d49-a073-aa64fd4e374c
-- title:
--   Idx Group
-- statement:
--   Definitions and structural lemmas for Idx Group, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LatticeColumns/IdxGroup.lean

import Definitions.hex_4c.hex_9a.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeColumns_UnitaryLevelClosureSubgroup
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
namespace PIW.MassDataColumns
open Formalism.BasicNotions Formalism.L2.SG.HidaSetting Formalism.L2.SG.AdBridge Formalism.L2.SG.TypedSets Formalism.L2.SG.Measures Formalism.L2.SG.Sub
  Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
def KfBridgeStep : Prop :=
  ∀ (I : Formalism.MainNotions.S.AutInst) (hb : AdBridgeIso I) (y : I.Gf), y ∈ I.Kset →
    (splitA I.cm.sig I.J (toHA I hb (1, y))).2 ∈ Kf I.cm.sig I.J (I.L : Set (Fin I.n → I.E))
theorem finHA_mul {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (x y : X.B.I.Gf) :
    finHA X hb (x * y) = finHA X hb x * finHA X hb y := by
  unfold finHA
  have e : ((1 : X.B.I.Ginf), x * y) = ((1 : X.B.I.Ginf), x) * ((1 : X.B.I.Ginf), y) := by
    ext <;> simp
  rw [e, map_mul, map_mul, Prod.snd_mul]
theorem finHA_inv {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (x : X.B.I.Gf) :
    finHA X hb x⁻¹ = (finHA X hb x)⁻¹ := by
  unfold finHA
  have e : ((1 : X.B.I.Ginf), x⁻¹) = ((1 : X.B.I.Ginf), x)⁻¹ := by
    ext <;> simp
  rw [e, map_inv, map_inv, Prod.snd_inv]
theorem finHA_one {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) : finHA X hb 1 = 1 := by
  unfold finHA
  have e : ((1 : X.B.I.Ginf), (1 : X.B.I.Gf)) = 1 := rfl
  rw [e, map_one, map_one, Prod.snd_one]
theorem mem_conjugate_level_iff {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (u : D.what₂.Word)
    (z : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) :
    z ∈ K2u X hb u ↔
      ∃ k ∈ X.K2, finHA X hb (X.xu u) * finHA X hb k * (finHA X hb (X.xu u))⁻¹ = z := by
  unfold K2u levelUnitary
  constructor
  · rintro ⟨y, ⟨k, hk, rfl⟩, rfl⟩
    exact ⟨k, hk, rfl⟩
  · rintro ⟨k, hk, rfl⟩
    exact ⟨_, ⟨k, hk, rfl⟩, rfl⟩
def unitaryLevelIntersection {D : D7} (X : HidaSetting D) (hb : AdBridgeIso X.B.I) (hK : X.LevelSubgroupCharacter) (u : D.what₂.Word) :
    Subgroup (Hsub (Af X.B.I.F) X.B.I.cm.sig X.B.I.J (frameOf X u)) where
  carrier := Subtype.val ⁻¹' K2u X hb u
  one_mem' := by
    refine (mem_conjugate_level_iff X hb u _).2 ⟨1, hK.1, ?_⟩
    rw [finHA_one, mul_one, mul_inv_cancel]
    rfl
  mul_mem' := by
    intro a b ha hb'
    obtain ⟨k1, hk1, e1⟩ := (mem_conjugate_level_iff X hb u _).1 ha
    obtain ⟨k2, hk2, e2⟩ := (mem_conjugate_level_iff X hb u _).1 hb'
    refine (mem_conjugate_level_iff X hb u _).2 ⟨k1 * k2, hK.2.1 _ hk1 _ hk2, ?_⟩
    change _ = (a : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J) * (b : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)
    rw [finHA_mul, ← e1, ← e2]
    group
  inv_mem' := by
    intro a ha
    obtain ⟨k1, hk1, e1⟩ := (mem_conjugate_level_iff X hb u _).1 ha
    refine (mem_conjugate_level_iff X hb u _).2 ⟨k1⁻¹, hK.2.2.1 _ hk1, ?_⟩
    change _ = (a : HA (Af X.B.I.F) X.B.I.cm.sig X.B.I.J)⁻¹
    rw [finHA_inv, ← e1]
    group
end PIW.MassDataColumns


