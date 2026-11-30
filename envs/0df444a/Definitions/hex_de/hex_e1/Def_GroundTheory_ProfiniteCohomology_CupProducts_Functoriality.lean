-- Prove2me | Definitions.hex_de.hex_e1.Def_GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
-- name    : GroundTheory_ProfiniteCohomology_CupProducts_Functoriality
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-11-29T21:29:43.657593+00:00
-- url     : https://prove2.me/theorems/dee16f49-e95b-572b-9aef-ed9d708c0764
-- title:
--   Functoriality
-- statement:
--   Definitions and structural lemmas for Functoriality, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/CupProducts/Functoriality.lean

import Mathlib
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.cochainsMapAlong_zero
attribute [local simp] GroundTheory.ProfCoh.cohomologyMapAlong_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
namespace GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory TensorProduct groupCohomology GroundTheory.GroupCoh
universe u
variable {k G H : Type u} [CommRing k] [Group G] [Group H]
section Tensor
variable (φ : H →* G)
def resTensorHom {A B : Rep.{u} k G} {A' B' : Rep.{u} k H} (f : Rep.res φ A ⟶ A')
    (g : Rep.res φ B ⟶ B') : Rep.res φ (A ⊗ B) ⟶ A' ⊗ B' :=
  (f ⊗ₘ g : Rep.res φ A ⊗ Rep.res φ B ⟶ A' ⊗ B')
@[simp]
theorem resTensorHom_tmul {A B : Rep.{u} k G} {A' B' : Rep.{u} k H} (f : Rep.res φ A ⟶ A')
    (g : Rep.res φ B ⟶ B') (a : A) (b : B) :
    (resTensorHom φ f g).hom (a ⊗ₜ[k] b : (A ⊗ B : Rep k G)) = f.hom a ⊗ₜ[k] g.hom b :=
  rfl
def resTensorIso (A B : Rep.{u} k G) : Rep.res φ (A ⊗ B) ≅ Rep.res φ A ⊗ Rep.res φ B :=
  Iso.refl (Rep.res φ A ⊗ Rep.res φ B)
@[simp]
theorem resTensorIso_hom_tmul (A B : Rep.{u} k G) (a : A) (b : B) :
    (resTensorIso φ A B).hom.hom (a ⊗ₜ[k] b : (A ⊗ B : Rep k G)) =
      (a ⊗ₜ[k] b : (Rep.res φ A ⊗ Rep.res φ B : Rep k H)) :=
  rfl
end Tensor
variable [TopologicalSpace G] [TopologicalSpace H] [IsTopologicalGroup G] [IsTopologicalGroup H]
section Naturality
variable {A A' B B' : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep A'] [IsDiscreteRep B]
  [IsDiscreteRep B'] {p q n : ℕ}
end Naturality
section MapAlong
variable (φ : H →* G) (hφ : Continuous φ) {A B : Rep.{u} k G} {A' B' : Rep.{u} k H}
  [IsDiscreteRep A] [IsDiscreteRep B] [IsDiscreteRep A'] [IsDiscreteRep B'] {p q n : ℕ}
end MapAlong
section Restriction
variable {A B : Rep.{u} k G} [IsDiscreteRep A] [IsDiscreteRep B] {p q n : ℕ}
end Restriction
section Inflation
variable (A B : Rep.{u} k G) (N : Subgroup G) [N.Normal]
def invariantsTensorLinearMap :
    (A.quotientToInvariants N ⊗ B.quotientToInvariants N : Rep k (G ⧸ N)) →ₗ[k]
      (A ⊗ B).quotientToInvariants N :=
  (TensorProduct.map (Submodule.subtype _) (Submodule.subtype _)).codRestrict _ fun z => by
    induction z using TensorProduct.induction_on with
    | zero => simp
    | tmul a b =>
      intro s
      exact congrArg₂ (TensorProduct.tmul k) (a.2 s) (b.2 s)
    | add x y hx hy =>
      rw [map_add]
      exact Submodule.add_mem _ hx hy
omit [TopologicalSpace G] [IsTopologicalGroup G] in
@[simp]
theorem coe_invariantsTensorLinearMap_tmul (a : A.quotientToInvariants N)
    (b : B.quotientToInvariants N) :
    (invariantsTensorLinearMap A B N (a ⊗ₜ[k] b) : (A ⊗ B : Rep k G)) =
      ((a : A) ⊗ₜ[k] (b : B) : (A ⊗ B : Rep k G)) :=
  rfl
def invariantsTensorHom :
    A.quotientToInvariants N ⊗ B.quotientToInvariants N ⟶ (A ⊗ B).quotientToInvariants N :=
  Rep.ofHom ⟨invariantsTensorLinearMap A B N, fun g => by
    induction g using QuotientGroup.induction_on with | H g => ?_
    apply TensorProduct.ext'
    intro a b
    exact Subtype.ext rfl⟩
variable {A B} [IsDiscreteRep A] [IsDiscreteRep B] {p q n : ℕ}
instance isDiscreteRep_quotientToInvariants_tensor :
    IsDiscreteRep ((A ⊗ B).quotientToInvariants N) :=
  isDiscreteRep_quotientToInvariants_of_normal (A ⊗ B) N
end Inflation
end GroundTheory.ProfCoh


