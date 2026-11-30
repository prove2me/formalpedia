-- Prove2me | Definitions.hex_bf.hex_e8.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
-- name    : GroundTheory_LocalFields_AbstractLocalReciprocity_NormGroups
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-28T05:04:38.433039+00:00
-- url     : https://prove2.me/theorems/bfe8169f-2fcb-42e6-9117-5c98c5b4eb02
-- title:
--   Norm Groups
-- statement:
--   Definitions and structural lemmas for Norm Groups, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/LocalFields/AbstractLocalReciprocity/NormGroups.lean

import Mathlib
import Definitions.hex_ff.hex_27.Def_GroundTheory_LocalFields_AbstractLocalReciprocity_Isomorphism
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
namespace GroundTheory.LocalField.Abstract
section Abelian
variable {G : Type*} [Group G] [TopologicalSpace G]
def IsAbelianExtension (K L : OpenSubgroup G) : Prop :=
  L ≤ K ∧ commutator (K : Subgroup G) ≤ (L : Subgroup G).subgroupOf K
variable {K L : OpenSubgroup G}
theorem IsAbelianExtension.le (h : IsAbelianExtension K L) : L ≤ K :=
  h.1
variable [IsTopologicalGroup G]
def maxAbelian (hLK : L ≤ K) : OpenSubgroup G where
  toSubgroup :=
    ((L : Subgroup G).subgroupOf K ⊔ commutator (K : Subgroup G)).map (K : Subgroup G).subtype
  isOpen' := Subgroup.isOpen_mono (H₁ := (L : Subgroup G))
    (fun x hx => ⟨⟨x, hLK hx⟩, Subgroup.mem_sup_left (Subgroup.mem_subgroupOf.2 hx), rfl⟩) L.isOpen
end Abelian
section NormGroup
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  (A : Type*) [CommGroup A] [MulDistribMulAction G A]
noncomputable def normGroup (K L : OpenSubgroup G) : Subgroup (fixedModule A (K : Subgroup G)) :=
  (norm A (K : Subgroup G) (L : Subgroup G)).range
variable {A}
end NormGroup
namespace ClassFieldData
variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {A : Type*} [CommGroup A] [MulDistribMulAction G A]
  (D : ClassFieldData G A) (hax : ClassFieldAxiom G A) [IsDiscreteModule G A]
section Reciprocity
variable {K L : OpenSubgroup G}
end Reciprocity
section Limitation
variable {K L : OpenSubgroup G}
include D hax
end Limitation
section Correspondence
variable {K L L' : OpenSubgroup G}
include D hax
end Correspondence
end ClassFieldData
end GroundTheory.LocalField.Abstract


