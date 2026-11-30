-- Prove2me | Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
-- name    : Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T11:39:20.611662+00:00
-- url     : https://prove2.me/theorems/845fcd5b-882f-5234-bea4-87e4195dbe63
-- title:
--   Is Lattice Map Sub Iff
-- statement:
--   Definitions and structural lemmas for Is Lattice Map Sub Iff, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean

import Definitions.hex_4b.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RingIndep
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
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
namespace Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
section Poly
variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)
end Poly
structure Iso2 (R₁ F₁ R₂ F₂ : Type) [CommRing R₁] [Field F₁] [Algebra R₁ F₁] [CommRing R₂] [Field F₂]
    [Algebra R₂ F₂] where
  φR : R₁ ≃+* R₂
  φF : F₁ ≃+* F₂
  h : ∀ x, φF (algebraMap R₁ F₁ x) = algebraMap R₂ F₂ (φR x)
section Sub
variable {R₁ F₁ R₂ F₂ : Type} [CommRing R₁] [Field F₁] [Algebra R₁ F₁] [CommRing R₂] [Field F₂] [Algebra R₂ F₂]
def Iso2.symm (J : Iso2 R₁ F₁ R₂ F₂) : Iso2 R₂ F₂ R₁ F₁ where
  φR := J.φR.symm
  φF := J.φF.symm
  h x := by
    apply J.φF.injective
    rw [RingEquiv.apply_symm_apply, J.h, RingEquiv.apply_symm_apply]
variable (J : Iso2 R₁ F₁ R₂ F₂) {k : ℕ}
def mapSub (L : Submodule R₁ (Fin k → F₁)) : Submodule R₂ (Fin k → F₂) where
  carrier := {y | (fun i => J.φF.symm (y i)) ∈ L}
  add_mem' := by
    intro x y hx hy
    have : (fun i => J.φF.symm ((x + y) i)) = (fun i => J.φF.symm (x i)) + fun i => J.φF.symm (y i) := by
      funext i; simp
    show (fun i => J.φF.symm ((x + y) i)) ∈ L
    rw [this]; exact L.add_mem hx hy
  zero_mem' := by
    have : (fun i => J.φF.symm ((0 : Fin k → F₂) i)) = 0 := by funext i; simp
    show (fun i => J.φF.symm ((0 : Fin k → F₂) i)) ∈ L
    rw [this]; exact L.zero_mem
  smul_mem' := by
    intro c x hx
    have : (fun i => J.φF.symm ((c • x) i)) = J.φR.symm c • fun i => J.φF.symm (x i) := by
      funext i
      simp only [Pi.smul_apply, Algebra.smul_def, map_mul]
      rw [show J.φF.symm (algebraMap R₂ F₂ c) = algebraMap R₁ F₁ (J.φR.symm c) from J.symm.h c]
    show (fun i => J.φF.symm ((c • x) i)) ∈ L
    rw [this]; exact L.smul_mem _ hx
theorem mem_mapSub (L : Submodule R₁ (Fin k → F₁)) (y : Fin k → F₂) :
    y ∈ mapSub J L ↔ (fun i => J.φF.symm (y i)) ∈ L := Iff.rfl
theorem mapSub_symm (L : Submodule R₁ (Fin k → F₁)) : mapSub J.symm (mapSub J L) = L := by
  ext x
  rw [mem_mapSub, mem_mapSub]
  simp [Iso2.symm]
theorem mapSub_symm' (L : Submodule R₂ (Fin k → F₂)) : mapSub J (mapSub J.symm L) = L := by
  ext x
  rw [mem_mapSub, mem_mapSub]
  simp [Iso2.symm]
def mapSubEquiv : Submodule R₁ (Fin k → F₁) ≃ Submodule R₂ (Fin k → F₂) where
  toFun := mapSub J
  invFun := mapSub J.symm
  left_inv := mapSub_symm J
  right_inv := mapSub_symm' J
end Sub
end Formalism.MainNotions.flipOneThree.Pf
end


