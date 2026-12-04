-- Prove2me | Definitions.hex_72.hex_1e.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
-- name    : GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_Levels
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-03T23:56:55.463911+00:00
-- url     : https://prove2.me/theorems/721e870f-81bc-5426-a3ab-4971528651b5
-- title:
--   Levels
-- statement:
--   Definitions and structural lemmas for Levels, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/GlobalClassFormation/IdeleLimits/Levels.lean

import Mathlib
import Definitions.hex_af.hex_42.Def_GroundTheory_ProfiniteCohomology_GlobalClassFormation_IdeleLimits_NormalFixingSubgroupGaloisClosure
import Definitions.hex_85.hex_b9.Def_GroundTheory_ProfiniteCohomology_FilteredHomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory NumberField IntermediateField GroundTheory.Global GroundTheory.Global.AdeleBaseChange
  FiniteSubfield IdeleLimit
local notation "ℚ̄" => AlgebraicClosure ℚ
noncomputable section
variable {K : FiniteSubfield}
section Transition
variable {F E : FiniteSubfield} [Fact (K ≤ F)] [Fact (K ≤ E)] [Fact (F ≤ E)]
  [F.1.fixingSubgroup.Normal] [E.1.fixingSubgroup.Normal]
instance : IsScalarTower K.1 F.1 E.1 := IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
variable (K F E) in

def levelRestrict : (E.1 ≃ₐ[K.1] E.1) →* (F.1 ≃ₐ[K.1] F.1) :=
  AlgEquiv.restrictNormalHom (F := K.1) (K₁ := E.1) F.1
theorem coe_levelRestrict_apply (τ : E.1 ≃ₐ[K.1] E.1) (x : F.1) :
    algebraMap F.1 E.1 (levelRestrict K F E τ x) = τ (algebraMap F.1 E.1 x) :=
  AlgEquiv.restrictNormal_commutes τ F.1 x
theorem continuous_levelRestrict : Continuous (levelRestrict K F E) :=
  continuous_of_discreteTopology
theorem ideleMap_smul (τ : E.1 ≃ₐ[K.1] E.1) (x : IdeleGroup F.1) :
    ideleMap (Fact.out : F ≤ E) (levelRestrict K F E τ • x) = τ • ideleMap (Fact.out : F ≤ E) x := by
  rw [smul_idele_eq_ideleEquiv, smul_idele_eq_ideleEquiv]
  exact (ideleEquiv_ideleEmbedding_of_comm ((levelRestrict K F E τ : F.1 ≃ₐ[K.1] F.1) : F.1 ≃+* F.1)
    (τ : E.1 ≃+* E.1) (fun y ↦ (coe_levelRestrict_apply τ y).symm) x).symm
variable (K F E) in

def levelMap : Rep.res (levelRestrict K F E) (ideleRep K.1 F.1) ⟶ ideleRep K.1 E.1 :=
  Rep.ofHom ⟨(MonoidHom.toAdditive (ideleMap (Fact.out : F ≤ E))).toIntLinearMap,
    fun τ => LinearMap.ext fun x => congrArg Additive.ofMul (ideleMap_smul τ x.toMul)⟩
variable (K F E) in

def levelTransition (n : ℕ) : cohomology (ideleRep K.1 F.1) n ⟶ cohomology (ideleRep K.1 E.1) n :=
  cohomologyMapAlong (levelRestrict K F E) continuous_levelRestrict (levelMap K F E) n
end Transition
end
end GroundTheory.ProfCoh


