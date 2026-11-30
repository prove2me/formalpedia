-- Prove2me | Definitions.hex_ff.hex_c4.Def_GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
-- name    : GroundTheory_ProfiniteCohomology_RealPlaces_LocalCohomologyIsoHomologyMapNormCochains
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-29T12:11:23.698491+00:00
-- url     : https://prove2.me/theorems/ffc4140a-7de0-5c1c-8398-a531c771ebb5
-- title:
--   Local Cohomology Iso Homology Map Norm Cochains
-- statement:
--   Definitions and structural lemmas for Local Cohomology Iso Homology Map Norm Cochains, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/ProfiniteCohomology/RealPlaces/LocalCohomologyIsoHomologyMapNormCochains.lean

import Mathlib
import Definitions.hex_f4.hex_00.Def_GroundTheory_ProfiniteCohomology_RealPlaces_ConeDefs
import Definitions.hex_c5.hex_7a.Def_GroundTheory_ProfiniteCohomology_CompactSupportCohomology_Pairing
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_19.hex_7b.Thm_GroundTheory_ProfCoh_cochainsMapAlong_id
import Theorems.hex_b4.hex_b2.Thm_GroundTheory_ProfCoh_cochainsMapAlong_zero
import Theorems.hex_1f.hex_3e.Thm_GroundTheory_ProfCoh_cohomologyMapAlong_id
import Theorems.hex_8c.hex_51.Thm_GroundTheory_ProfCoh_compactCohomologyMap_id
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_47.hex_85.Thm_P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
import Theorems.hex_d6.hex_19.Thm_P2M_GroundTheory_ProfCoh_prodComplex_d_hom_apply__e6c3fe13ab77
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
attribute [local simp] GroundTheory.ProfCoh.compactCohomologyMap_id
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_LeibnizPairing_homology_homology__dae187d8c8b7
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
set_option maxSynthPendingDepth 1
namespace GroundTheory.ProfCoh
open CategoryTheory Limits
universe u
section ProdHomology
variable {k : Type u} [CommRing k] (M N : CochainComplex (ModuleCat.{u} k) ℕ)
noncomputable def prodHomologyToProd (n : ℕ) :
    (prodComplex M N).homology n ⟶ ModuleCat.of k (M.homology n × N.homology n) :=
  ModuleCat.ofHom ((HomologicalComplex.homologyMap (prodFst M N) n).hom.prod
    (HomologicalComplex.homologyMap (prodSnd M N) n).hom)
theorem prodHomologyToProd_bijective (n : ℕ) :
    Function.Bijective (prodHomologyToProd M N n).hom := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro h hh
    obtain ⟨c, rfl⟩ :=
      (ModuleCat.epi_iff_surjective ((prodComplex M N).homologyπ n)).1 inferInstance h
    have h1 : ∃ y : M.X ((ComplexShape.up ℕ).prev n), (M.d _ n).hom y =
        (M.iCycles n).hom ((HomologicalComplex.cyclesMap (prodFst M N) n).hom c) := by
      refine (homologyπ_eq_zero_iff _ _).1 ?_
      rw [← homologyMap_homologyπ_apply]
      exact congrArg Prod.fst hh
    have h2 : ∃ y : N.X ((ComplexShape.up ℕ).prev n), (N.d _ n).hom y =
        (N.iCycles n).hom ((HomologicalComplex.cyclesMap (prodSnd M N) n).hom c) := by
      refine (homologyπ_eq_zero_iff _ _).1 ?_
      rw [← homologyMap_homologyπ_apply]
      exact congrArg Prod.snd hh
    obtain ⟨y1, hy1⟩ := h1
    obtain ⟨y2, hy2⟩ := h2
    refine (homologyπ_eq_zero_iff _ c).2 ⟨show (prodComplex M N).X _ from (y1, y2), ?_⟩
    rw [prodComplex_d_hom_apply', hy1, hy2, iCycles_cyclesMap_apply, iCycles_cyclesMap_apply]
    rfl
  · rintro ⟨h1, h2⟩
    obtain ⟨c1, hc1⟩ := (ModuleCat.epi_iff_surjective (M.homologyπ n)).1 inferInstance h1
    obtain ⟨c2, hc2⟩ := (ModuleCat.epi_iff_surjective (N.homologyπ n)).1 inferInstance h2
    obtain ⟨c', hc'⟩ := exists_iCycles_eq (K := prodComplex M N)
      (show (prodComplex M N).X n from ((M.iCycles n).hom c1, (N.iCycles n).hom c2)) (by
        rw [CochainComplex.next, prodComplex_d_hom_apply]
        exact Prod.ext (iCycles_d_apply _ n (n + 1) c1) (iCycles_d_apply _ n (n + 1) c2))
    refine ⟨((prodComplex M N).homologyπ n).hom c', Prod.ext ?_ ?_⟩
    · change (HomologicalComplex.homologyMap (prodFst M N) n).hom _ = h1
      rw [homologyMap_homologyπ_apply, ← hc1]
      congr 1
      apply (ModuleCat.mono_iff_injective (M.iCycles n)).1 inferInstance
      rw [iCycles_cyclesMap_apply, hc']
      rfl
    · change (HomologicalComplex.homologyMap (prodSnd M N) n).hom _ = h2
      rw [homologyMap_homologyπ_apply, ← hc2]
      congr 1
      apply (ModuleCat.mono_iff_injective (N.iCycles n)).1 inferInstance
      rw [iCycles_cyclesMap_apply, hc']
      rfl
noncomputable def prodHomologyIso (n : ℕ) :
    (prodComplex M N).homology n ≅ ModuleCat.of k (M.homology n × N.homology n) :=
  (LinearEquiv.ofBijective (prodHomologyToProd M N n).hom
    (prodHomologyToProd_bijective M N n)).toModuleIso
theorem isIso_homologyMap_prodFst {n : ℕ} (hN : IsZero (N.homology n)) :
    IsIso (HomologicalComplex.homologyMap (prodFst M N) n) := by
  rw [ConcreteCategory.isIso_iff_bijective]
  have hb := prodHomologyToProd_bijective M N n
  constructor
  · intro x y hxy
    refine hb.1 (Prod.ext hxy ?_)
    exact (ModuleCat.subsingleton_of_isZero hN).elim _ _
  · intro m
    obtain ⟨h, hh⟩ := hb.2 (m, 0)
    exact ⟨h, congrArg Prod.fst hh⟩
end ProdHomology
section DegZeroHomology
variable {k : Type u} [CommRing k] (E : ModuleCat.{u} k)
theorem isZero_degZeroComplex_homology_succ (n : ℕ) :
    IsZero ((degZeroComplex E).homology (n + 1)) :=
  ShortComplex.isZero_homology_of_isZero_X₂ _
    (ModuleCat.isZero_of_subsingleton ((degZeroComplex E).X (n + 1)))
noncomputable def degZeroHomologyIso : (degZeroComplex E).homology 0 ≅ E :=
  (degZeroComplex E).isoHomologyπ₀.symm ≪≫
    (degZeroComplex E).iCyclesIso 0 1 (by simp) (degZeroComplex_d E 0 1)
end DegZeroHomology
section Tate
variable {k G : Type u} [CommRing k] [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {H : ι → Type u} [∀ v, Group (H v)] [∀ v, TopologicalSpace (H v)]
  [∀ v, IsTopologicalGroup (H v)] (φ : ∀ v, H v →ₜ* G)
  {κ : Type u} {F : κ → Type u} [∀ w, Group (F w)] [∀ w, TopologicalSpace (F w)]
  [∀ w, IsTopologicalGroup (F w)] [∀ w, Fintype (F w)] (ψ : ∀ w, F w →ₜ* G)
  (A : Rep.{u} k G) [IsDiscreteRep A] (Aᵥ : ∀ v, Rep.{u} k (H v))
  [∀ v, IsDiscreteRep (Aᵥ v)] (a : ∀ v, Rep.res (φ v).toMonoidHom A ⟶ Aᵥ v)
  (Aᵣ : ∀ w, Rep.{u} k (F w)) [∀ w, IsDiscreteRep (Aᵣ w)]
  (ar : ∀ w, Rep.res (ψ w).toMonoidHom A ⟶ Aᵣ w)
section Terms
noncomputable def tateLocalCohomologyIso (n : ℕ) :
    (tateLocalComplex Aᵥ Aᵣ).homology n ≅
      ModuleCat.of k ((∀ v, cohomology (Aᵥ v) n) × (∀ w, cohomology (Aᵣ w) n)) :=
  prodHomologyIso _ _ n ≪≫
    ((localCohomologyIso Aᵥ n).toLinearEquiv.prodCongr (localCohomologyIso Aᵣ n).toLinearEquiv).toModuleIso
noncomputable def tateGlobalCohomologyIso (n : ℕ) :
    (tateGlobalComplex A Aᵣ).homology (n + 1) ≅ cohomology A (n + 1) :=
  @asIso _ _ _ _ (HomologicalComplex.homologyMap (prodFst _ _) (n + 1))
    (isIso_homologyMap_prodFst (cochainsComplex A) (degZeroComplex (ModuleCat.of k (∀ w, Aᵣ w)))
      (isZero_degZeroComplex_homology_succ _ n))
noncomputable def tateGlobalCohomologyZeroIso :
    (tateGlobalComplex A Aᵣ).homology 0 ≅ ModuleCat.of k (cohomology A 0 × ∀ w, Aᵣ w) :=
  prodHomologyIso _ _ 0 ≪≫
    ((LinearEquiv.refl k (cohomology A 0)).prodCongr
      (degZeroHomologyIso (ModuleCat.of k (∀ w, Aᵣ w))).toLinearEquiv).toModuleIso
theorem tateCompactRes_prodFst :
    tateCompactRes φ ψ A Aᵥ a Aᵣ ar ≫ prodFst _ _ = prodFst _ _ ≫ localRes φ A Aᵥ a :=
  prodLift_prodFst _ _
theorem tateCompactRes_prodSnd :
    tateCompactRes φ ψ A Aᵥ a Aᵣ ar ≫ prodSnd _ _ =
      prodFst _ _ ≫ localRes ψ A Aᵣ ar + prodSnd _ _ ≫ normCochains Aᵣ :=
  prodLift_prodSnd _ _
noncomputable def tateGlobalToLocal (n : ℕ) :
    cohomology A n ⟶ ModuleCat.of k ((∀ v, cohomology (Aᵥ v) n) × (∀ w, cohomology (Aᵣ w) n)) :=
  ModuleCat.ofHom ((globalToLocal φ A Aᵥ a n).hom.prod (globalToLocal ψ A Aᵣ ar n).hom)
theorem homologyMap_tateCompactRes_succ (n : ℕ) :
    HomologicalComplex.homologyMap (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) (n + 1) ≫
        (tateLocalCohomologyIso Aᵥ Aᵣ (n + 1)).hom =
      (tateGlobalCohomologyIso A Aᵣ n).hom ≫ tateGlobalToLocal φ ψ A Aᵥ a Aᵣ ar (n + 1) := by
  have e1 : HomologicalComplex.homologyMap (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) (n + 1) ≫
      HomologicalComplex.homologyMap (prodFst _ _) (n + 1) ≫ (localCohomologyIso Aᵥ (n + 1)).hom =
      (tateGlobalCohomologyIso A Aᵣ n).hom ≫ globalToLocal φ A Aᵥ a (n + 1) := by
    rw [← HomologicalComplex.homologyMap_comp_assoc, tateCompactRes_prodFst,
      HomologicalComplex.homologyMap_comp_assoc, homologyMap_localRes_localCohomologyIso_hom]
    rfl
  have hz : HomologicalComplex.homologyMap
      (prodSnd (cochainsComplex A) (degZeroComplex (ModuleCat.of k (∀ w, Aᵣ w)))) (n + 1) = 0 :=
    (isZero_degZeroComplex_homology_succ _ n).eq_of_tgt _ _
  have e2 : HomologicalComplex.homologyMap (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) (n + 1) ≫
      HomologicalComplex.homologyMap (prodSnd _ _) (n + 1) ≫ (localCohomologyIso Aᵣ (n + 1)).hom =
      (tateGlobalCohomologyIso A Aᵣ n).hom ≫ globalToLocal ψ A Aᵣ ar (n + 1) := by
    rw [← HomologicalComplex.homologyMap_comp_assoc, tateCompactRes_prodSnd,
      HomologicalComplex.homologyMap_add, HomologicalComplex.homologyMap_comp,
      HomologicalComplex.homologyMap_comp, hz, zero_comp, add_zero, Category.assoc,
      homologyMap_localRes_localCohomologyIso_hom]
    rfl
  refine ModuleCat.hom_ext (LinearMap.ext fun z => Prod.ext ?_ ?_)
  · exact hom_apply_hom_apply_of_comp_eq e1 z
  · exact hom_apply_hom_apply_of_comp_eq e2 z
end Terms
section Sequence
noncomputable def tateToGlobal (n : ℕ) :
    tateCompactCohomology φ ψ A Aᵥ a Aᵣ ar n ⟶ cohomology A n :=
  HomologicalComplex.homologyMap
    (mappingCoconeNat.fst (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) ≫ prodFst _ _) n
noncomputable def tateLocalToCompact (n : ℕ) :
    ModuleCat.of k ((∀ v, cohomology (Aᵥ v) n) × (∀ w, cohomology (Aᵣ w) n)) ⟶
      tateCompactCohomology φ ψ A Aᵥ a Aᵣ ar (n + 1) :=
  (tateLocalCohomologyIso Aᵥ Aᵣ n).inv ≫
    mappingCoconeNat.homologyδ (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) n
theorem tateToGlobal_succ (n : ℕ) :
    tateToGlobal φ ψ A Aᵥ a Aᵣ ar (n + 1) =
      HomologicalComplex.homologyMap (mappingCoconeNat.fst (tateCompactRes φ ψ A Aᵥ a Aᵣ ar))
        (n + 1) ≫ (tateGlobalCohomologyIso A Aᵣ n).hom :=
  HomologicalComplex.homologyMap_comp _ _ _
@[reassoc (attr := simp)]
theorem tateToGlobal_tateGlobalToLocal (n : ℕ) :
    tateToGlobal φ ψ A Aᵥ a Aᵣ ar (n + 1) ≫ tateGlobalToLocal φ ψ A Aᵥ a Aᵣ ar (n + 1) = 0 := by
  refine (congrArg (· ≫ tateGlobalToLocal φ ψ A Aᵥ a Aᵣ ar (n + 1))
    (tateToGlobal_succ φ ψ A Aᵥ a Aᵣ ar n)).trans ?_
  refine (Category.assoc _ _ _).trans ?_
  refine (congrArg (_ ≫ ·) (homologyMap_tateCompactRes_succ φ ψ A Aᵥ a Aᵣ ar n).symm).trans ?_
  exact (mappingCoconeNat.homologyMap_fst_homologyMap_assoc _ _ _).trans zero_comp
@[reassoc (attr := simp)]
theorem tateGlobalToLocal_tateLocalToCompact (n : ℕ) :
    tateGlobalToLocal φ ψ A Aᵥ a Aᵣ ar (n + 1) ≫ tateLocalToCompact φ ψ A Aᵥ a Aᵣ ar (n + 1) = 0 := by
  rw [← cancel_epi (tateGlobalCohomologyIso A Aᵣ n).hom, comp_zero, ← Category.assoc,
    ← homologyMap_tateCompactRes_succ]
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
    (mappingCoconeNat.homologyMap_homologyδ _ _))
@[reassoc (attr := simp)]
theorem tateLocalToCompact_tateToGlobal (n : ℕ) :
    tateLocalToCompact φ ψ A Aᵥ a Aᵣ ar n ≫ tateToGlobal φ ψ A Aᵥ a Aᵣ ar (n + 1) = 0 := by
  refine (congrArg (tateLocalToCompact φ ψ A Aᵥ a Aᵣ ar n ≫ ·)
    (tateToGlobal_succ φ ψ A Aᵥ a Aᵣ ar n)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·)
    (mappingCoconeNat.homologyδ_homologyMap_fst_assoc _ _ _)).trans (by rw [zero_comp, comp_zero]))
end Sequence
section Zero
noncomputable def tateToGlobalZero :
    tateCompactCohomology φ ψ A Aᵥ a Aᵣ ar 0 ⟶ ModuleCat.of k (cohomology A 0 × ∀ w, Aᵣ w) :=
  HomologicalComplex.homologyMap (mappingCoconeNat.fst (tateCompactRes φ ψ A Aᵥ a Aᵣ ar)) 0 ≫
    (tateGlobalCohomologyZeroIso A Aᵣ).hom
noncomputable def tateGlobalZeroToLocal :
    ModuleCat.of k (cohomology A 0 × ∀ w, Aᵣ w) ⟶
      ModuleCat.of k ((∀ v, cohomology (Aᵥ v) 0) × (∀ w, cohomology (Aᵣ w) 0)) :=
  (tateGlobalCohomologyZeroIso A Aᵣ).inv ≫
    HomologicalComplex.homologyMap (tateCompactRes φ ψ A Aᵥ a Aᵣ ar) 0 ≫
      (tateLocalCohomologyIso Aᵥ Aᵣ 0).hom
@[reassoc (attr := simp)]
theorem tateToGlobalZero_tateGlobalZeroToLocal :
    tateToGlobalZero φ ψ A Aᵥ a Aᵣ ar ≫ tateGlobalZeroToLocal φ ψ A Aᵥ a Aᵣ ar = 0 := by
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
    ((mappingCoconeNat.homologyMap_fst_homologyMap_assoc _ 0 _).trans zero_comp))
@[reassoc (attr := simp)]
theorem tateGlobalZeroToLocal_tateLocalToCompact :
    tateGlobalZeroToLocal φ ψ A Aᵥ a Aᵣ ar ≫ tateLocalToCompact φ ψ A Aᵥ a Aᵣ ar 0 = 0 := by
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) ((Category.assoc _ _ _).trans
    ((congrArg (_ ≫ ·) (Iso.hom_inv_id_assoc _ _)).trans
      (mappingCoconeNat.homologyMap_homologyδ _ 0)))).trans comp_zero)
section NormClass
variable {F' : Type u} [Group F'] [TopologicalSpace F'] [IsTopologicalGroup F'] [Fintype F']
noncomputable def normClass (B : Rep.{u} k F') [IsDiscreteRep B] (m : B) : cohomology B 0 :=
  ((cochainsComplex B).homologyπ 0).hom ((cochainsComplex B).cyclesMk
    (zeroCochain B (B.ρ.norm m)) 1 (by simp) (d_zeroCochain_norm B m))
end NormClass
end Zero
end Tate
end GroundTheory.ProfCoh


