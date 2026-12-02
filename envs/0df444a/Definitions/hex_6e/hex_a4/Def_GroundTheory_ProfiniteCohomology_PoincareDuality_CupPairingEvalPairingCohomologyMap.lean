-- Prove2me | Definitions.hex_6e.hex_a4.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
-- name    : GroundTheory_ProfiniteCohomology_PoincareDuality_CupPairingEvalPairingCohomologyMap
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-02T11:00:56.494732+00:00
-- url     : https://prove2.me/theorems/6ea4b3aa-c596-5de8-98bb-6757ef17c5e0
-- title:
--   Cup Pairing Eval Pairing Cohomology Map
-- statement:
--   Definitions and structural lemmas for Cup Pairing Eval Pairing Cohomology Map, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/PoincareDuality/CupPairingEvalPairingCohomologyMap.lean

import Mathlib
import Definitions.hex_ca.hex_1e.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_NsmulEqZeroOfNonemptyAddEquiv
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_df.hex_1d.Def_GroundTheory_ProfiniteCohomology_ShapiroDefs
import Definitions.hex_ec.hex_0f.Def_GroundTheory_ProfiniteCohomology_PoincareDuality_Torsion
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer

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
open CategoryTheory MonoidalCategory Limits
universe u
attribute [local instance 2000] Rep.hV2
section Additive
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
end Additive
section Natural
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (D : Rep.{u} k G) [IsDiscreteRep D] {n m r s : ℕ} (h : r + s = m) (t : cohomology D m →+ ZMod n)
end Natural
section Biproduct
variable {k G : Type u} [CommRing k] [Group G]
instance hasFiniteBiproducts_rep : HasFiniteBiproducts (Rep.{u} k G) :=
  HasFiniteBiproducts.of_hasFiniteProducts
theorem biproduct_eq_sum {J : Type} [Fintype J] (X : J → Rep.{u} k G) (x : ((⨁ X : Rep.{u} k G) : Type u)) :
    x = ∑ j, (biproduct.ι X j).hom ((biproduct.π X j).hom x) :=
  calc x = (𝟙 (⨁ X) : ⨁ X ⟶ ⨁ X).hom x := rfl
    _ = (∑ j, biproduct.π X j ≫ biproduct.ι X j : ⨁ X ⟶ ⨁ X).hom x := by
      rw [biproduct.total (f := X)]
    _ = _ := by
      rw [Rep.sum_hom, Representation.IntertwiningMap.sum_apply]
      rfl
instance finite_biproduct {J : Type} [Fintype J] (X : J → Rep.{u} k G) [∀ j, Finite (X j)] :
    Finite ((⨁ X : Rep.{u} k G) : Type u) :=
  Finite.of_injective (fun x : ((⨁ X : Rep.{u} k G) : Type u) => fun j => (biproduct.π X j).hom x) fun x y hxy => by
    rw [biproduct_eq_sum X x, biproduct_eq_sum X y]
    exact Finset.sum_congr rfl fun j _ => congrArg (biproduct.ι X j).hom (congrFun hxy j)
variable [TopologicalSpace G] [IsTopologicalGroup G]
instance isDiscreteRep_dualRep_biproduct (D : Rep.{u} k G) [IsDiscreteRep D] {J : Type} [Fintype J]
    (X : J → Rep.{u} k G) [∀ j, IsDiscreteRep (X j)] [∀ j, Finite (X j)] :
    IsDiscreteRep (dualRep D (⨁ X)) :=
  isDiscreteRep_dualRep D (⨁ X)
end Biproduct
section Embedding
variable {k Γ : Type u} [CommRing k] [Group Γ] [TopologicalSpace Γ] [IsTopologicalGroup Γ]
def fixingOpenSubgroup (M : Rep.{u} k Γ) [IsDiscreteRep M] [Finite M] : OpenSubgroup Γ where
  toSubgroup := ⨅ m : M, stabilizer M.ρ m
  isOpen' := by
    refine Subgroup.isOpen_of_mem_nhds _ (g := 1) ?_
    rw [Subgroup.coe_iInf]
    exact Filter.iInter_mem.2 fun m => (isOpen_stabilizer M m).mem_nhds (one_mem _)
variable {n : ℕ}
def charHom (W : Subgroup Γ) (M : Rep.{u} (ULift.{u} ℤ) Γ) (hW : ∀ w ∈ W, ∀ m : M, M.ρ w m = m)
    (χ : M →+ ZMod n) : Rep.res W.subtype M ⟶ zmodRep.{u} W n :=
  Rep.ofHom ⟨(uliftIntLinearEquivAddHom (Rep.res W.subtype M) (zmodRep.{u} W n)).symm
    ((AddEquiv.ulift : ULift.{u} (ZMod n) ≃+ ZMod n).symm.toAddMonoidHom.comp χ), fun w => by
      refine LinearMap.ext fun m => ?_
      change ULift.up (χ (M.ρ w m)) = ULift.up (χ m)
      rw [hW w w.2 m]⟩
end Embedding
end GroundTheory.ProfCoh


