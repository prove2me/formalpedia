-- Prove2me | Definitions.hex_88.hex_51.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_LineLatticeMeanSumEqTsumPairOrbits
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-28T10:45:51.372363+00:00
-- url     : https://prove2.me/theorems/8851849a-4ee3-5b10-92ff-fd730b95c50d
-- title:
--   Line Lattice Mean Sum Eq Tsum Pair Orbits
-- statement:
--   Definitions and structural lemmas for Line Lattice Mean Sum Eq Tsum Pair Orbits, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/LineLatticeMeanSumEqTsumPairOrbits.lean

import Mathlib
import Definitions.hex_27.hex_1f.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_IsLatMeasurableConst
import Definitions.hex_df.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurePreservingMulLeft
import Definitions.hex_59.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsSmallEqZero
import Definitions.hex_a4.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MeasurableTranslatedLatticeFunctionsStatement
import Definitions.hex_d0.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatticeNonzeroVectorPairNormalForms
import Theorems.hex_df.hex_7f.Thm_Formalism_FrobeniusOrbits_galEquiv_apply
import Theorems.hex_6d.hex_fb.Thm_Formalism_GaloisCohomology_scalRep_apply
import Theorems.hex_3d.hex_2b.Thm_Formalism_GradedWeylDivisibility_CoeffHom_mul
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
open MeasureTheory NumberField Matrix Finset Formalism.MainNotions.S GlobalTheory.Count GlobalTheory.FlagMeas GlobalTheory.FlagBase
noncomputable section
namespace GlobalTheory.PairOrbit
variable {E : Type} [Field E] [NumberField E] {j : ℕ}
def emb (γ : GL (Fin j) E) : MatInf E j := fun w a b => w.embedding ((γ : Matrix (Fin j) (Fin j) E) a b)
def vecAt (y : Fin j → E) (g : MatInf E j) : VecInf E j :=
  fun w => (Matrix.of (g w))⁻¹ *ᵥ fun a => w.embedding (y a)
def Carries (γ : GL (Fin j) E) (L L' : Submodule (𝓞 E) (Fin j → E)) : Prop :=
  ∀ y, (γ : Matrix (Fin j) (Fin j) E) *ᵥ y ∈ L' ↔ y ∈ L
omit [NumberField E] in
theorem carries_one (L : Submodule (𝓞 E) (Fin j → E)) : Carries 1 L L := fun y => by simp
omit [NumberField E] in
theorem Carries.mul {γ δ : GL (Fin j) E} {L L' L'' : Submodule (𝓞 E) (Fin j → E)} (h' : Carries δ L' L'')
    (h : Carries γ L L') : Carries (δ * γ) L L'' := fun y => by
  rw [Units.val_mul, ← Matrix.mulVec_mulVec, h', h]
omit [NumberField E] in
theorem mul_mulVec (γ δ : GL (Fin j) E) (y : Fin j → E) :
    ((γ * δ : GL (Fin j) E) : Matrix (Fin j) (Fin j) E) *ᵥ y =
      (γ : Matrix (Fin j) (Fin j) E) *ᵥ ((δ : Matrix (Fin j) (Fin j) E) *ᵥ y) := by
  rw [Units.val_mul, Matrix.mulVec_mulVec]
omit [NumberField E] in
theorem inv_mulVec (γ : GL (Fin j) E) (y : Fin j → E) :
    ((γ⁻¹ : GL (Fin j) E) : Matrix (Fin j) (Fin j) E) *ᵥ ((γ : Matrix (Fin j) (Fin j) E) *ᵥ y) = y := by
  rw [← mul_mulVec, inv_mul_cancel, Units.val_one, Matrix.one_mulVec]
omit [NumberField E] in
theorem mulVec_inv (γ : GL (Fin j) E) (y : Fin j → E) :
    (γ : Matrix (Fin j) (Fin j) E) *ᵥ (((γ⁻¹ : GL (Fin j) E) : Matrix (Fin j) (Fin j) E) *ᵥ y) = y := by
  rw [← mul_mulVec, mul_inv_cancel, Units.val_one, Matrix.one_mulVec]
omit [NumberField E] in
theorem Carries.inv {γ : GL (Fin j) E} {L L' : Submodule (𝓞 E) (Fin j → E)} (h : Carries γ L L') :
    Carries γ⁻¹ L' L := fun y => by
  rw [← h, mulVec_inv]
def vecHom (g : MatInf E j) : (Fin j → E) →+ VecInf E j where
  toFun y := vecAt y g
  map_zero' := by
    funext w
    simp only [vecAt, Pi.zero_apply, map_zero]
    exact Matrix.mulVec_zero _
  map_add' y z := by
    funext w
    simp only [vecAt, Pi.add_apply, map_add]
    exact Matrix.mulVec_add _ _ _
local instance countable_GL : Countable (GL (Fin j) E) := by
  have : Countable E := Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.symm.toEquiv
  have : Countable (Matrix (Fin j) (Fin j) E) := inferInstanceAs (Countable (Fin j → Fin j → E))
  exact Units.val_injective.countable
variable (E j) in

abbrev Cls : Type :=
  Quot (fun Λ Λ' : {Λ : Submodule (𝓞 E) (Fin j → E) // Submodule.IsLattice E Λ} =>
      ∃ γ : GL (Fin j) E, ∀ y, (γ : Matrix (Fin j) (Fin j) E) *ᵥ y ∈ Λ'.1 ↔ y ∈ Λ.1)
local instance countable_field : Countable E := Countable.of_equiv _ (Module.finBasis ℚ E).equivFun.symm.toEquiv
local instance countable_cls : Countable (Cls E j) := by
  have : Countable {Λ : Submodule (𝓞 E) (Fin j → E) // Submodule.IsLattice E Λ} := by
    have h : ∀ Λ : {Λ : Submodule (𝓞 E) (Fin j → E) // Submodule.IsLattice E Λ}, ∃ s : Finset (Fin j → E),
        Submodule.span (𝓞 E) (s : Set (Fin j → E)) = Λ.1 := fun Λ => Λ.2.fg
    choose s hs using h
    exact Function.Injective.countable (f := s) fun a b hab => Subtype.ext (by rw [← hs a, ← hs b, hab])
  infer_instance
local instance countable_ideal : Countable (Ideal (𝓞 E)) := by
  have : Countable (𝓞 E) := RingOfIntegers.coe_injective.countable
  have h : ∀ 𝔞 : Ideal (𝓞 E), ∃ s : Finset (𝓞 E), Ideal.span (s : Set (𝓞 E)) = 𝔞 := fun 𝔞 =>
    IsNoetherian.noetherian 𝔞
  choose s hs using h
  exact Function.Injective.countable (f := s) fun a b hab => by rw [← hs a, ← hs b, hab]
def autSub (L : Submodule (𝓞 E) (Fin j → E)) : Subgroup (GL (Fin j) E) where
  carrier := {γ | Carries γ L L}
  mul_mem' ha hb := Carries.mul ha hb
  one_mem' := carries_one L
  inv_mem' ha := Carries.inv ha
def stabSub (L : Submodule (𝓞 E) (Fin j → E)) (x : Fin j → E) : Subgroup (GL (Fin j) E) where
  carrier := {γ | Carries γ L L ∧ (γ : Matrix (Fin j) (Fin j) E) *ᵥ x = x}
  mul_mem' ha hb := ⟨Carries.mul ha.1 hb.1, by rw [mul_mulVec, hb.2, ha.2]⟩
  one_mem' := ⟨carries_one L, by simp⟩
  inv_mem' {a} ha := ⟨Carries.inv ha.1, by
    have := inv_mulVec a x
    rwa [ha.2] at this⟩
end GlobalTheory.PairOrbit


