-- Prove2me | Definitions.hex_d3.hex_ac.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
-- name    : Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CubeResApply
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T08:01:54.5375+00:00
-- url     : https://prove2.me/theorems/d3acf249-871a-5ca6-90dc-74e0b8b4e66d
-- title:
--   Cube Res Apply
-- statement:
--   Definitions and structural lemmas for Cube Res Apply, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CubeResApply.lean

import Mathlib
import Definitions.hex_7e.hex_2c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_HodgeWedgeFields_H1CommutesBaseChange
import Definitions.hex_95.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_CechModulesFunctorShortExactOfIsAffineOpen
import Definitions.hex_e1.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_QuasicoherentCohomology_TopologicalKrullDimLeOfIrreducibleCloseds
import Theorems.hex_4c.hex_b0.Thm_GlobalTheory_CechDR_SemiHom_coe_mOm
import Theorems.hex_aa.hex_12.Thm_GlobalTheory_Cube_SemiHom_homology_cechClass
import Theorems.hex_74.hex_c1.Thm_GlobalTheory_Kempf_interSheaf_map_hom_app
import Theorems.hex_e3.hex_78.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_map
import Theorems.hex_ef.hex_3f.Thm_GlobalTheory_Kempf_interSheaf_obj_obj_obj
import Theorems.hex_55.hex_a0.Thm_GlobalTheory_Kempf_toInter_app_hom_app
import Theorems.hex_f6.hex_5b.Thm_GlobalTheory_QCoh_biprodSectionsEquiv_apply
import Theorems.hex_f3.hex_c6.Thm_GlobalTheory_QCoh_germLinear_apply
import Theorems.hex_45.hex_23.Thm_GlobalTheory_QCoh_homAppLinear_apply
import Theorems.hex_17.hex_6c.Thm_GlobalTheory_QCoh_pointOfPrime_primeIdealOf
import Theorems.hex_b0.hex_a7.Thm_GlobalTheory_QCoh_primeIdealOf_pointOfPrime
import Theorems.hex_7d.hex_4e.Thm_GlobalTheory_QCoh_resBasicOpen_apply
import Theorems.hex_1b.hex_0a.Thm_GlobalTheory_QCoh_resLinear_apply
import Theorems.hex_88.hex_86.Thm_GlobalTheory_QCoh_sectionsBaseLinear_apply
import Theorems.hex_1f.hex_5a.Thm_GlobalTheory_QCoh_stalkLinearEquiv_apply
import Theorems.hex_ee.hex_20.Thm_GlobalTheory_QCoh_stalkLinear_add
import Theorems.hex_7a.hex_61.Thm_GlobalTheory_QCoh_stalkLinear_zero
import Theorems.hex_4e.hex_fa.Thm_GlobalTheory_QCoh_structureRingHom_id
import Theorems.hex_f8.hex_b0.Thm_GlobalTheory_SheafLES_map_comp
import Theorems.hex_19.hex_66.Thm_GlobalTheory_SheafLES_map_id
import Theorems.hex_f3.hex_c1.Thm_GlobalTheory_SheafLES_map_zero_hom
import Theorems.hex_28.hex_c3.Thm_GlobalTheory_SheafLES_res_id
import Theorems.hex_19.hex_92.Thm_GlobalTheory_SheafLES_toAbSheaf_map_hom
import Theorems.hex_83.hex_e0.Thm_GlobalTheory_SheafLES_toAbSheaf_obj_obj
import Theorems.hex_b0.hex_1d.Thm_GlobalTheory_SheafPull_closedEquiv_apply
import Theorems.hex_fc.hex_64.Thm_GlobalTheory_SheafPull_pushEquiv_apply
import Theorems.hex_27.hex_b5.Thm_GlobalTheory_cechAbAug_apply
import Theorems.hex_46.hex_e3.Thm_GlobalTheory_cechAbCubeMap_app_apply
import Theorems.hex_82.hex_57.Thm_GlobalTheory_cechAbHMap_id
import Theorems.hex_73.hex_ea.Thm_GlobalTheory_cechAbHZeroEquiv_symm_apply
import Theorems.hex_72.hex_b0.Thm_GlobalTheory_coh_disjointEquiv_apply
import Theorems.hex_45.hex_09.Thm_GlobalTheory_coh_sigmaEquiv_lof
import Theorems.hex_8e.hex_d0.Thm_GlobalTheory_locCubeMap_app_toLocCube
import Theorems.hex_86.hex_4e.Thm_GlobalTheory_locCubeMap_id
import Theorems.hex_a8.hex_a9.Thm_GlobalTheory_presheafCechHZeroEquiv_symm_apply
import Theorems.hex_db.hex_dd.Thm_GlobalTheory_sectionsOn_equivOfSMul_apply
import Theorems.hex_eb.hex_38.Thm_P2M_GlobalTheory_SheafLES___map_026ec4bafb10
import Theorems.hex_66.hex_b3.Thm_P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
import Theorems.hex_02.hex_41.Thm_P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
import Theorems.hex_11.hex_b7.Thm_P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.CechDR.SemiHom.coe_mOm
attribute [local simp] GlobalTheory.Cube.SemiHom.homology_cechClass
attribute [local simp] GlobalTheory.Kempf.interSheaf_map_hom_app
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_map
attribute [local simp] GlobalTheory.Kempf.interSheaf_obj_obj_obj
attribute [local simp] GlobalTheory.Kempf.toInter_app_hom_app
attribute [local simp] GlobalTheory.QCoh.biprodSectionsEquiv_apply
attribute [local simp] GlobalTheory.QCoh.germLinear_apply
attribute [local simp] GlobalTheory.QCoh.homAppLinear_apply
attribute [local simp] GlobalTheory.QCoh.pointOfPrime_primeIdealOf
attribute [local simp] GlobalTheory.QCoh.primeIdealOf_pointOfPrime
attribute [local simp] GlobalTheory.QCoh.resBasicOpen_apply
attribute [local simp] GlobalTheory.QCoh.resLinear_apply
attribute [local simp] GlobalTheory.QCoh.sectionsBaseLinear_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinearEquiv_apply
attribute [local simp] GlobalTheory.QCoh.stalkLinear_add
attribute [local simp] GlobalTheory.QCoh.stalkLinear_zero
attribute [local simp] GlobalTheory.QCoh.structureRingHom_id
attribute [local simp] GlobalTheory.SheafLES.map_id
attribute [local simp] GlobalTheory.SheafLES.map_zero_hom
attribute [local simp] GlobalTheory.SheafLES.res_id
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_map_hom
attribute [local simp] GlobalTheory.SheafLES.toAbSheaf_obj_obj
attribute [local simp] GlobalTheory.SheafPull.closedEquiv_apply
attribute [local simp] GlobalTheory.SheafPull.pushEquiv_apply
attribute [local simp] GlobalTheory.cechAbAug_apply
attribute [local simp] GlobalTheory.cechAbCubeMap_app_apply
attribute [local simp] GlobalTheory.cechAbHMap_id
attribute [local simp] GlobalTheory.cechAbHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.coh.disjointEquiv_apply
attribute [local simp] GlobalTheory.coh.sigmaEquiv_lof
attribute [local simp] GlobalTheory.locCubeMap_app_toLocCube
attribute [local simp] GlobalTheory.locCubeMap_id
attribute [local simp] GlobalTheory.presheafCechHZeroEquiv_symm_apply
attribute [local simp] GlobalTheory.sectionsOn.equivOfSMul_apply
attribute [local simp] P2M_GlobalTheory_SheafLES___map_026ec4bafb10
attribute [local simp] P2M_GlobalTheory_SheafLES_map___ee3a67e9aebf
attribute [local simp] P2M_GlobalTheory_cohOn___map_6ba3242e7e5e
attribute [local simp] P2M_GlobalTheory_cohOn_map___8dd9b9fe2c60


set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory Opposite Limits Simplicial
namespace GlobalTheory.CompanionTheory.Hodge.Nerve
variable {R : Type} [CommRing R]
section Cochains
variable {C : Type} [Category.{0} C]
abbrev NC (G : C ⥤ ModuleCat.{0} R) (n : ℕ) : Type :=
  ∀ c : Fin (n + 1) ⥤ C, G.obj (c.obj (Fin.last n))
def pullNC (G : C ⥤ ModuleCat.{0} R) {m n : ℕ} (θ : Fin (m + 1) →o Fin (n + 1)) : NC G m →ₗ[R] NC G n :=
  LinearMap.pi fun c ↦ (G.map (c.map (homOfLE (Fin.le_last (θ (Fin.last m)))))).hom ∘ₗ
    LinearMap.proj (R := R) (φ := fun c : Fin (m + 1) ⥤ C ↦ (G.obj (c.obj (Fin.last m)) : Type))
      (θ.monotone.functor ⋙ c)
theorem map_map_chain (G : C ⥤ ModuleCat.{0} R) {n : ℕ} (c : Fin (n + 1) ⥤ C) {x y z : Fin (n + 1)} (a : x ≤ y)
    (b : y ≤ z) (v : G.obj (c.obj x)) :
    (G.map (c.map (homOfLE b))).hom ((G.map (c.map (homOfLE a))).hom v) =
      (G.map (c.map (homOfLE (a.trans b)))).hom v := by
  rw [← ModuleCat.comp_apply, ← G.map_comp, ← c.map_comp]
  rfl
def cosimp (G : C ⥤ ModuleCat.{0} R) : CosimplicialObject (ModuleCat.{0} R) where
  obj n := ModuleCat.of R (NC G n.len)
  map θ := ModuleCat.ofHom (pullNC G θ.toOrderHom)
  map_id n := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ funext fun c ↦ ?_)
    have e : c.map (homOfLE (Fin.le_last (Fin.last n.len))) = 𝟙 _ := c.map_id _
    change (G.map (c.map (homOfLE (Fin.le_last (Fin.last n.len))))).hom (f c) = f c
    rw [e, G.map_id]
    rfl
  map_comp {a b d} θ ψ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ funext fun c ↦ ?_)
    change (G.map (c.map _)).hom (f ((θ ≫ ψ).toOrderHom.monotone.functor ⋙ c)) =
      (G.map (c.map _)).hom ((G.map (c.map (homOfLE (ψ.toOrderHom.monotone (Fin.le_last (θ.toOrderHom (Fin.last a.len))))))).hom
        (f (θ.toOrderHom.monotone.functor ⋙ ψ.toOrderHom.monotone.functor ⋙ c)))
    exact (map_map_chain G c _ _ _).symm
def cosimpMap {G G' : C ⥤ ModuleCat.{0} R} (φ : G ⟶ G') : cosimp G ⟶ cosimp G' where
  app n := ModuleCat.ofHom (LinearMap.pi fun c ↦ (φ.app _).hom ∘ₗ
    LinearMap.proj (R := R) (φ := fun c : Fin (n.len + 1) ⥤ C ↦ (G.obj (c.obj (Fin.last n.len)) : Type)) c)
  naturality a b θ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun f ↦ funext fun c ↦ ?_)
    exact congr(($(φ.naturality (c.map (homOfLE (Fin.le_last (θ.toOrderHom (Fin.last a.len)))))).hom _))
def cosimpFunctor : (C ⥤ ModuleCat.{0} R) ⥤ CosimplicialObject (ModuleCat.{0} R) where
  obj := cosimp
  map := cosimpMap
  map_id _ := rfl
  map_comp _ _ := rfl
def nerveCx : (C ⥤ ModuleCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  cosimpFunctor ⋙ AlgebraicTopology.alternatingCofaceMapComplex (ModuleCat.{0} R)
instance : (nerveCx (R := R) (C := C)).PreservesZeroMorphisms where
  map_zero G G' := by
    refine HomologicalComplex.hom_ext _ _ fun n ↦ ModuleCat.hom_ext (LinearMap.ext fun f ↦ funext fun c ↦ ?_)
    change (0 : G.obj _ ⟶ G'.obj _).hom (f c) = 0
    rfl
def dNC (G : C ⥤ ModuleCat.{0} R) (n : ℕ) : NC G n →ₗ[R] NC G (n + 1) :=
  ∑ i : Fin (n + 2), ((-1 : R) ^ (i : ℕ)) • pullNC G (Fin.succAboveOrderEmb i).toOrderHom
@[simps] def toMod (F : C ⥤ CommAlgCat.{0} R) : C ⥤ ModuleCat.{0} R where
  obj T := ModuleCat.of R (F.obj T)
  map φ := ModuleCat.ofHom (GlobalTheory.CatCoh.mp F φ).toLinearMap
  map_id T := ModuleCat.hom_ext (LinearMap.ext fun b ↦ GlobalTheory.CatCoh.mp_id F T b)
  map_comp φ ψ := ModuleCat.hom_ext (LinearMap.ext fun b ↦ GlobalTheory.CatCoh.mp_comp F φ ψ b)
end Cochains
section Cube
variable {P : Type} [SemilatticeInf P] {κ : Type} (e : κ → P)
def cubeRes (G : Pᵒᵖ ⥤ ModuleCat.{0} R) {s t : Finset κ} (h : s ⊆ t) :
    (∀ hs : PLift s.Nonempty, G.obj (op (s.inf' hs.down e))) →ₗ[R]
      ∀ ht : PLift t.Nonempty, G.obj (op (t.inf' ht.down e)) :=
  LinearMap.pi fun _ ↦ if hs : s.Nonempty then
    (G.map (homOfLE (Finset.inf'_mono e h hs)).op).hom ∘ₗ
      LinearMap.proj (R := R) (φ := fun hs : PLift s.Nonempty ↦ (G.obj (op (s.inf' hs.down e)) : Type)) ⟨hs⟩
  else 0
theorem cubeRes_apply (G : Pᵒᵖ ⥤ ModuleCat.{0} R) {s t : Finset κ} (h : s ⊆ t)
    (x : ∀ hs : PLift s.Nonempty, G.obj (op (s.inf' hs.down e))) (hs : s.Nonempty) (ht : PLift t.Nonempty) :
    cubeRes e G h x ht = (G.map (homOfLE (Finset.inf'_mono e h hs)).op).hom (x ⟨hs⟩) := by
  simp [cubeRes, hs]
theorem cubeRes_empty (G : Pᵒᵖ ⥤ ModuleCat.{0} R) {s t : Finset κ} (h : s ⊆ t)
    (x : ∀ hs : PLift s.Nonempty, G.obj (op (s.inf' hs.down e))) (hs : ¬ s.Nonempty) (ht : PLift t.Nonempty) :
    cubeRes e G h x ht = 0 := by
  simp [cubeRes, hs]
def cubeOf (G : Pᵒᵖ ⥤ ModuleCat.{0} R) : Cube.{0} κ R :=
  Cube.mk (fun s ↦ ModuleCat.of R (∀ hs : PLift s.Nonempty, G.obj (op (s.inf' hs.down e))))
    (fun h ↦ cubeRes e G h)
    (fun s x ↦ funext fun hs ↦ by
      rw [cubeRes_apply e G _ x hs.down hs]
      exact congr(($(G.map_id (op (s.inf' hs.down e)))).hom (x hs)))
    (fun {s t w} h h' x ↦ funext fun hw ↦ by
      by_cases hs : s.Nonempty
      · rw [cubeRes_apply e G h' _ (hs.mono h) hw, cubeRes_apply e G h x hs ⟨hs.mono h⟩,
          cubeRes_apply e G (h.trans h') x hs hw, ← ModuleCat.comp_apply, ← G.map_comp]
        rfl
      · rw [cubeRes_empty e G (h.trans h') x hs hw]
        by_cases ht : t.Nonempty
        · rw [cubeRes_apply e G h' _ ht hw, cubeRes_empty e G h x hs ⟨ht⟩, map_zero]
        · rw [cubeRes_empty e G h' _ ht hw])
def cubeOfMap {G G' : Pᵒᵖ ⥤ ModuleCat.{0} R} (φ : G ⟶ G') : cubeOf e G ⟶ cubeOf e G' :=
  Cube.homMk (fun s ↦ LinearMap.pi fun hs ↦ (φ.app _).hom ∘ₗ
      LinearMap.proj (R := R) (φ := fun hs : PLift s.Nonempty ↦ (G.obj (op (s.inf' hs.down e)) : Type)) hs)
    (fun {s t} h x ↦ funext fun ht ↦ by
      by_cases hs : s.Nonempty
      · refine ((congrArg (φ.app _).hom (cubeRes_apply e G h x hs ht)).trans ?_).trans
          (cubeRes_apply e G' h _ hs ht).symm
        exact congr(($(φ.naturality (homOfLE (Finset.inf'_mono e h hs)).op)).hom (x ⟨hs⟩))
      · exact ((congrArg (φ.app _).hom (cubeRes_empty e G h x hs ht)).trans (map_zero _)).trans
          (cubeRes_empty e G' h _ hs ht).symm)
def cubeOfFunctor : (Pᵒᵖ ⥤ ModuleCat.{0} R) ⥤ Cube.{0} κ R where
  obj := cubeOf e
  map := cubeOfMap e
  map_id G := by
    ext s
    rfl
  map_comp φ ψ := by
    ext s
    rfl
def cechOf [LinearOrder κ] : (Pᵒᵖ ⥤ ModuleCat.{0} R) ⥤ CochainComplex (ModuleCat.{0} R) ℕ :=
  cubeOfFunctor e ⋙ cechFunctor κ R
instance : (cubeOfFunctor (R := R) e).PreservesZeroMorphisms := ⟨fun G G' ↦ by ext s; rfl⟩
instance [LinearOrder κ] : (cechOf (R := R) e).PreservesZeroMorphisms := by
  unfold cechOf
  infer_instance
end Cube
section Coinduced
variable {P : Type} [SemilatticeInf P]
def coind (M : P → ModuleCat.{0} R) : Pᵒᵖ ⥤ ModuleCat.{0} R where
  obj a := ModuleCat.of R (∀ b : {b : P // b ≤ a.unop}, M b.1)
  map {a a'} φ := ModuleCat.ofHom
    { toFun := fun f b ↦ f ⟨b.1, b.2.trans (leOfHom φ.unop)⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  map_id _ := rfl
  map_comp _ _ := rfl
def toCoind (G : Pᵒᵖ ⥤ ModuleCat.{0} R) : G ⟶ coind fun b ↦ G.obj (op b) where
  app a := ModuleCat.ofHom
    { toFun := fun x b ↦ (G.map (homOfLE b.2).op).hom x
      map_add' := fun x y ↦ funext fun b ↦ map_add _ x y
      map_smul' := fun r x ↦ funext fun b ↦ map_smul _ r x }
  naturality a a' φ := by
    refine ModuleCat.hom_ext (LinearMap.ext fun x ↦ funext fun b ↦ ?_)
    change (G.map (homOfLE b.2).op).hom ((G.map φ).hom x) = (G.map (homOfLE (b.2.trans (leOfHom φ.unop))).op).hom x
    rw [← ModuleCat.comp_apply, ← G.map_comp]
    rfl
end Coinduced
end GlobalTheory.CompanionTheory.Hodge.Nerve


