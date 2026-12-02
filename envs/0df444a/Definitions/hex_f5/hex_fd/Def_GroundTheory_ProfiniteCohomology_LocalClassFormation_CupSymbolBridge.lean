-- Prove2me | Definitions.hex_f5.hex_fd.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge
-- name    : GroundTheory_ProfiniteCohomology_LocalClassFormation_CupSymbolBridge
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-02T09:37:16.930164+00:00
-- url     : https://prove2.me/theorems/f5fd2154-ea78-5ec9-ab10-9da92e0666b7
-- title:
--   Cup Symbol Bridge
-- statement:
--   Definitions and structural lemmas for Cup Symbol Bridge, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/LocalClassFormation/CupSymbolBridge.lean

import Mathlib
import Definitions.hex_04.hex_1f.Def_GroundTheory_ProfiniteCohomology_CupProducts
import Definitions.hex_00.hex_79.Def_GroundTheory_ProfiniteCohomology_CupProducts_Cocycles
import Definitions.hex_3c.hex_0f.Def_GroundTheory_ProfiniteCohomology_CohomologyFunctoriality
import Definitions.hex_f0.hex_1a.Def_GroundTheory_ProfiniteCohomology_LocalClassFormation_FiniteVanishing_IntScalars
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_5a.hex_05.Thm_GroundTheory_ProfCoh_isOpen_stabilizer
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
namespace GroundTheory.ProfCoh
open CategoryTheory Limits groupCohomology
section Bridge
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]
instance isDiscreteRep_uliftIntToIntRep : IsDiscreteRep (uliftIntToIntRep A) :=
  ⟨fun a => isOpen_stabilizer A a⟩
def cochainsULiftIntEquiv (n : ℕ) :
    (cochainsComplex A).X n ≃+ (cochainsComplex (uliftIntToIntRep A)).X n where
  toFun f := mkCochain _ (cochainOf A f) (isLocallyConstant_cochainOf f)
  invFun f := mkCochain A (cochainOf _ f) (isLocallyConstant_cochainOf f)
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
@[simp]
theorem cochainOf_cochainsULiftIntEquiv (n : ℕ) (f : (cochainsComplex A).X n) :
    cochainOf (uliftIntToIntRep A) (cochainsULiftIntEquiv A n f) = cochainOf A f :=
  rfl
theorem cochainsULiftIntEquiv_d (i : ℕ) (f : (cochainsComplex A).X i) :
    cochainsULiftIntEquiv A (i + 1) ((cochainsComplex A).d i (i + 1) f) =
      (cochainsComplex (uliftIntToIntRep A)).d i (i + 1) (cochainsULiftIntEquiv A i f) := by
  apply cochainOf_injective
  rw [cochainOf_cochainsULiftIntEquiv, cochainOf_d, cochainOf_d, cochainOf_cochainsULiftIntEquiv]
  have := inhomogeneousCochains_d_uliftIntToIntRep A i (i + 1) (cochainOf A f)
  rw [groupCohomology.inhomogeneousCochains.d_def, groupCohomology.inhomogeneousCochains.d_def] at this
  exact this.symm
end Bridge
section BridgeH
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]
theorem cochainsULiftIntEquiv_d' (i j : ℕ) (f : (cochainsComplex A).X i) :
    cochainsULiftIntEquiv A j ((cochainsComplex A).d i j f) =
      (cochainsComplex (uliftIntToIntRep A)).d i j (cochainsULiftIntEquiv A i f) := by
  rcases eq_or_ne (i + 1) j with rfl | h
  · exact cochainsULiftIntEquiv_d A i f
  · have h' : ¬ (ComplexShape.up ℕ).Rel i j := h
    rw [HomologicalComplex.shape _ _ _ h', HomologicalComplex.shape _ _ _ h']
    rfl
theorem cochainsULiftIntEquiv_d_eq_zero_iff (i j : ℕ) (f : (cochainsComplex A).X i) :
    (cochainsComplex (uliftIntToIntRep A)).d i j (cochainsULiftIntEquiv A i f) = 0 ↔
      (cochainsComplex A).d i j f = 0 := by
  rw [← cochainsULiftIntEquiv_d', AddEquiv.map_eq_zero_iff]
theorem cochainsULiftIntEquiv_eq_d_iff (i j : ℕ) (f : (cochainsComplex A).X j)
    (z : (cochainsComplex (uliftIntToIntRep A)).X i) :
    (cochainsComplex (uliftIntToIntRep A)).d i j z = cochainsULiftIntEquiv A j f ↔
      (cochainsComplex A).d i j ((cochainsULiftIntEquiv A i).symm z) = f := by
  rw [← (cochainsULiftIntEquiv A j).injective.eq_iff, cochainsULiftIntEquiv_d',
    AddEquiv.apply_symm_apply]
noncomputable def kerULiftIntEquiv (n : ℕ) :
    LinearMap.ker ((cochainsComplex A).sc n).g.hom ≃+
      LinearMap.ker ((cochainsComplex (uliftIntToIntRep A)).sc n).g.hom where
  toFun x := ⟨cochainsULiftIntEquiv A n x.1,
    LinearMap.mem_ker.2 ((cochainsULiftIntEquiv_d_eq_zero_iff A n _ x.1).2 x.2)⟩
  invFun x := ⟨(cochainsULiftIntEquiv A n).symm x.1, LinearMap.mem_ker.2 ((cochainsULiftIntEquiv_d_eq_zero_iff A n _
      ((cochainsULiftIntEquiv A n).symm x.1)).1 x.2)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
theorem kerULiftIntEquiv_mem_range_iff (n : ℕ) (x : LinearMap.ker ((cochainsComplex A).sc n).g.hom) :
    (∃ z, ((cochainsComplex (uliftIntToIntRep A)).sc n).moduleCatToCycles z = kerULiftIntEquiv A n x) ↔
      ∃ z, ((cochainsComplex A).sc n).moduleCatToCycles z = x := by
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨(cochainsULiftIntEquiv A _).symm z, Subtype.ext
      ((cochainsULiftIntEquiv_eq_d_iff A _ n x.1 z).1 (congrArg Subtype.val hz))⟩
  · rintro ⟨z, hz⟩
    refine ⟨cochainsULiftIntEquiv A _ z, Subtype.ext ?_⟩
    exact (cochainsULiftIntEquiv_eq_d_iff A _ n x.1 (cochainsULiftIntEquiv A _ z)).2
      (congrArg Subtype.val hz)
noncomputable def homologyDataULiftIntEquiv (n : ℕ) :
    ((cochainsComplex A).sc n).moduleCatLeftHomologyData.H ≃+
      ((cochainsComplex (uliftIntToIntRep A)).sc n).moduleCatLeftHomologyData.H where
  toEquiv := Quotient.congr (kerULiftIntEquiv A n).toEquiv fun a b =>
by
    refine QuotientAddGroup.leftRel_apply.trans (Iff.trans ?_ QuotientAddGroup.leftRel_apply.symm)
    exact (kerULiftIntEquiv_mem_range_iff A n (-a + b)).symm
  map_add' x y := by
    induction x using Quotient.inductionOn
    induction y using Quotient.inductionOn
    rfl
end BridgeH
section BridgeCohomology
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]
noncomputable def cohomologyULiftIntAddEquiv (n : ℕ) :
    cohomology A n ≃+ cohomology (uliftIntToIntRep A) n :=
  ((cochainsComplex A).sc n).moduleCatHomologyIso.toLinearEquiv.toAddEquiv.trans
    ((homologyDataULiftIntEquiv A n).trans
      ((cochainsComplex (uliftIntToIntRep A)).sc n).moduleCatHomologyIso.toLinearEquiv.toAddEquiv.symm)
end BridgeCohomology
section BridgeMaps
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (A : Rep.{0} (ULift.{0} ℤ) G) [IsDiscreteRep A]
noncomputable def cocyclesULiftInt {n : ℕ} (z : cocycles A n) : cocycles (uliftIntToIntRep A) n :=
  (cochainsComplex (uliftIntToIntRep A)).cyclesMk (cochainsULiftIntEquiv A n (cocycleι A n z)) (n + 1)
    (by simp) ((cochainsULiftIntEquiv_d_eq_zero_iff A n (n + 1) _).2
      (congrArg (fun ψ => ψ.hom z) ((cochainsComplex A).iCycles_d n (n + 1))))
end BridgeMaps
end GroundTheory.ProfCoh


