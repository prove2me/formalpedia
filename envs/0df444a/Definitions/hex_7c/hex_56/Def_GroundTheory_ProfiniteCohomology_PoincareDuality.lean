-- Prove2me | Definitions.hex_7c.hex_56.Def_GroundTheory_ProfiniteCohomology_PoincareDuality
-- name    : GroundTheory_ProfiniteCohomology_PoincareDuality
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T16:13:36.362145+00:00
-- url     : https://prove2.me/theorems/7c563963-db22-59aa-ba91-bb2c1afa2fc4
-- title:
--   Poincare Duality
-- statement:
--   Definitions and structural lemmas for Poincare Duality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality.lean

import Mathlib
import Definitions.hex_b7.hex_33.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Devissage
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
section MapAlongEquiv
variable {k G H : Type u} [CommRing k] [Group G] [Group H] [TopologicalSpace G]
  [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
end MapAlongEquiv
section OpenSubgroupOf
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
end OpenSubgroupOf
section Transport
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
namespace DualityHypotheses
variable (H : DualityHypotheses n D)
abbrev fromSubgroupOf {U V : OpenSubgroup G} (hVU : V ≤ U) (C : Rep.{u} (ULift.{u} ℤ) G)
    [IsDiscreteRep C] (m : ℕ) :=
  cohomologyMapAlong (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from hVU)).symm.toMonoidHom
    (continuous_subgroupOfEquivOfLe_symm _) (resSubgroupOfHom _ C) m
end DualityHypotheses
end Transport
section Perfect
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
namespace DualityHypotheses
variable (H : DualityHypotheses n D)
omit [IsTopologicalGroup G] [CompactSpace G] [IsDiscreteRep D] in
variable (n) in

def zmodSubgroupOfHom {U V : OpenSubgroup G} (hVU : V ≤ U) :
    Rep.res (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from hVU)).symm.toMonoidHom
      (zmodRep.{u} ((V : Subgroup G).subgroupOf U) n) ⟶ zmodRep.{u} (V : Subgroup G) n :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
omit [IsTopologicalGroup G] [CompactSpace G] [IsDiscreteRep D] in
variable (n) in

def zmodSubgroupOfInvHom {U V : OpenSubgroup G} (hVU : V ≤ U) :
    Rep.res (Subgroup.subgroupOfEquivOfLe (show (V : Subgroup G) ≤ U from hVU)).toMonoidHom
      (zmodRep.{u} (V : Subgroup G) n) ⟶ zmodRep.{u} ((V : Subgroup G).subgroupOf U) n :=
  Rep.ofHom ⟨LinearMap.id, fun _ => rfl⟩
end DualityHypotheses
end Perfect
section Main
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {n : ℕ} [NeZero n] {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
namespace DualityHypotheses
variable (H : DualityHypotheses n D)
instance isDiscreteRep_dualRep_res (S : Subgroup G) (M : Rep.{u} (ULift.{u} ℤ) S) [IsDiscreteRep M]
    [Finite M] : IsDiscreteRep (dualRep (Rep.res S.subtype D) M) :=
  isDiscreteRep_dualRep _ _
end DualityHypotheses
end Main
section Top
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
def topOpenSubgroupEquiv : ((⊤ : OpenSubgroup G) : Subgroup G) ≃* G where
  toFun x := x
  invFun x := ⟨x, Subgroup.mem_top x⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl
end Top
section Group
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
  [TotallyDisconnectedSpace G] {n : ℕ} {D : Rep.{u} (ULift.{u} ℤ) G} [IsDiscreteRep D]
namespace DualityHypotheses
variable (H : DualityHypotheses n D)
def tTop : cohomology D 2 →+ ZMod n :=
  (H.t ⊤).toAddMonoidHom.comp
    (cohomologyRes D ((⊤ : OpenSubgroup G) : Subgroup G) 2).hom.toAddMonoidHom
variable [NeZero n]
end DualityHypotheses
end Group
end GroundTheory.ProfCoh


