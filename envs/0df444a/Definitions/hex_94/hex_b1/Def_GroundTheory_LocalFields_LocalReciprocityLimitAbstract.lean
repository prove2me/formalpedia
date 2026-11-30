-- Prove2me | Definitions.hex_94.hex_b1.Def_GroundTheory_LocalFields_LocalReciprocityLimitAbstract
-- name    : GroundTheory_LocalFields_LocalReciprocityLimitAbstract
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-29T08:09:21.065237+00:00
-- url     : https://prove2.me/theorems/94b17195-89f5-58f3-b2d1-79448adf9c33
-- title:
--   Local Reciprocity Limit Abstract
-- statement:
--   Definitions and structural lemmas for Local Reciprocity Limit Abstract, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/LocalReciprocityLimitAbstract.lean

import Mathlib
import Definitions.hex_8f.hex_ff.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_ReciprocityAbelianizationRestrictReciprocityLimi
import Definitions.hex_47.hex_2a.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Functoriality
import Theorems.hex_7a.hex_b3.Thm_GroundTheory_LocalField_Abstract_IsAbelianExtension_commutator_le
import Theorems.hex_e1.hex_3d.Thm_GroundTheory_LocalField_Abstract_cosetConj_mk
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
attribute [local simp] GroundTheory.LocalField.Abstract.cosetConj_mk


set_option autoImplicit false
namespace GroundTheory.LocalField.Abstract
section TopologicalAbelianization
variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [Group H]
  [TopologicalSpace H] [IsTopologicalGroup H]
theorem topologicalClosure_commutator_le_comap (f : G →* H) (hf : Continuous f) :
    (commutator G).topologicalClosure ≤ (commutator H).topologicalClosure.comap f := by
  refine Subgroup.topologicalClosure_minimal _ ?_
    ((Subgroup.isClosed_topologicalClosure _).preimage hf)
  rw [commutator, Subgroup.commutator_le]
  intro a _ b _
  rw [Subgroup.mem_comap, map_commutatorElement]
  exact Subgroup.le_topologicalClosure _
    (Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _))
def topologicalAbelianizationMap (f : G →* H) (hf : Continuous f) :
    TopologicalAbelianization G →* TopologicalAbelianization H :=
  QuotientGroup.map _ _ f (topologicalClosure_commutator_le_comap f hf)
@[simp]
theorem topologicalAbelianizationMap_mk (f : G →* H) (hf : Continuous f) (g : G) :
    topologicalAbelianizationMap f hf (g : TopologicalAbelianization G) =
      (f g : TopologicalAbelianization H) :=
  rfl
end TopologicalAbelianization
section Maps
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
omit [IsTopologicalGroup G] in
theorem continuous_inclusion {K K' : Subgroup G} (hK : K' ≤ K) :
    Continuous (Subgroup.inclusion hK) :=
  continuous_subtype_val.subtype_mk _
def limitRestrict {K K' : OpenSubgroup G} (hK : K' ≤ K) :
    TopologicalAbelianization (K' : Subgroup G) →* TopologicalAbelianization (K : Subgroup G) :=
  topologicalAbelianizationMap (Subgroup.inclusion hK) (continuous_inclusion hK)
@[simp]
theorem limitRestrict_mk {K K' : OpenSubgroup G} (hK : K' ≤ K) (g : (K' : Subgroup G)) :
    limitRestrict hK (g : TopologicalAbelianization (K' : Subgroup G)) =
      ((⟨g, hK g.2⟩ : (K : Subgroup G)) : TopologicalAbelianization (K : Subgroup G)) :=
  rfl
def conjHom (σ : G) (K : OpenSubgroup G) :
    (K : Subgroup G) →* ((conjOpen σ K : OpenSubgroup G) : Subgroup G) where
  toFun τ := ⟨σ * τ * σ⁻¹, τ, τ.2, rfl⟩
  map_one' := Subtype.ext (by simp)
  map_mul' τ τ' := Subtype.ext (by simp [mul_assoc])
theorem continuous_conjHom (σ : G) (K : OpenSubgroup G) : Continuous (conjHom σ K) :=
  ((continuous_const.mul continuous_subtype_val).mul continuous_const).subtype_mk _
def limitConj (σ : G) (K : OpenSubgroup G) :
    TopologicalAbelianization (K : Subgroup G) →*
      TopologicalAbelianization ((conjOpen σ K : OpenSubgroup G) : Subgroup G) :=
  topologicalAbelianizationMap (conjHom σ K) (continuous_conjHom σ K)
end Maps
namespace ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
end ClassFieldData
end GroundTheory.LocalField.Abstract


