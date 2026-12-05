-- Prove2me | solution 1 for GlobalTheory.GenMass.Fibre.isLat
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T16:06:06.454078+00:00
-- url     : https://prove2.me/submissions/b1a1bea4-7ea0-4a35-8229-dd56bbfe0020

import Mathlib
import Definitions.hex_b6.hex_ad.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_NGAnalytic
import Definitions.hex_e5.hex_46.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_DataInst
import Definitions.hex_d7.hex_58.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_StabilizerVolume_InVolumesAtOfSWS
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_1d.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianOrbitUniqueLatticeIntegralFramesStatement
import Definitions.hex_0c.hex_76.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianFrameWitnessIntegralChangeStatement
import Definitions.hex_80.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpanStatement
import Definitions.hex_e6.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermNoDefectPrimeToInvariantsStatement
import Definitions.hex_08.hex_26.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalLatticesCountEqProdLocalCountsBadPlaces
import Theorems.hex_20.hex_c9.Thm_GlobalTheory_TermLat_cj_mem
import Theorems.hex_de.hex_2b.Thm_GlobalTheory_TermLat_e_mem
import Theorems.hex_68.hex_f6.Thm_GlobalTheory_TermLat_es_mem
import Theorems.hex_aa.hex_0c.Thm_GlobalTheory_TermLat_exists_fin
import Theorems.hex_8b.hex_2a.Thm_GlobalTheory_TermLat_img_fg
import Theorems.hex_7c.hex_ee.Thm_GlobalTheory_TermLat_img_span
import Theorems.hex_24.hex_1f.Thm_GlobalTheory_TermLat_mem_LamStd
import Theorems.hex_88.hex_01.Thm_GlobalTheory_TermLat_mkW_prF
import Theorems.hex_32.hex_f9.Thm_GlobalTheory_TermLat_prF_es
import Theorems.hex_cd.hex_32.Thm_GlobalTheory_TermLat_prF_prF
import Theorems.hex_8b.hex_b4.Thm_GlobalTheory_TermLat_prF_smul
import Theorems.hex_a0.hex_e6.Thm_GlobalTheory_TermLat_rho_mkW
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false

section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
theorem hyperbolicQuotientLift_mem_of_perp_mem {L : Submodule M.L.O (H.Wb Fr.f)} (y : ↥(H.perp (H.X Fr.f)))
    (hy : H.mkW Fr.f y ∈ L) : rho Fr (H.mkW Fr.f y) ∈ Fr.LamStd L := by
  rw [rho_mkW]
  exact mem_LamStd Fr (fun b => by rw [prF_es]; exact M.L.O.zero_mem)
    (fun b => by rw [prF_e]; exact M.L.O.zero_mem)
    ⟨Fr.prF y, prF_perp Fr y⟩ (prF_prF Fr y).symm (by rw [mkW_prF]; exact hy)
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
theorem rho_mem {L : Submodule M.L.O (H.Wb Fr.f)} {x : H.Wb Fr.f} (hx : x ∈ L) :
    rho Fr x ∈ Fr.LamStd L := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  exact hyperbolicQuotientLift_mem_of_perp_mem Fr y hx
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
theorem LamStd_fg {L : Submodule M.L.O (H.Wb Fr.f)} (hL : Fr.IsInner L) : (Fr.LamStd L).FG := by
  obtain ⟨G, hG⟩ := hL.1
  refine ⟨(Finset.univ.image Fr.e ∪ Finset.univ.image Fr.es) ∪ G.image (rho Fr), le_antisymm ?_ ?_⟩
  · rw [Submodule.span_le]
    intro v hv
    simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_union,
      Set.mem_range, Set.mem_image, Finset.mem_coe] at hv
    rcases hv with (⟨a, rfl⟩ | ⟨a, rfl⟩) | ⟨g, hg, rfl⟩
    · exact e_mem Fr L a
    · exact es_mem Fr L a
    · exact rho_mem Fr (hG ▸ Submodule.subset_span hg)
  · refine Submodule.span_le.2 ?_
    rintro v ⟨h1, h2, w, hw, hwL⟩
    have hv : v = (∑ a, H.h v (Fr.es a) • Fr.e a + ∑ a, H.h v (Fr.e a) • Fr.es a) +
        rho Fr (H.mkW Fr.f w) := by
      rw [rho_mkW, hw, prF_prF]; simp only [FrameD.prF]; abel
    rw [SetLike.mem_coe, hv]
    refine Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sum_mem _ fun a _ => ?_)
      (Submodule.sum_mem _ fun a _ => ?_)) ?_
    · have := Submodule.smul_mem _ (⟨_, h1 a⟩ : M.L.O)
        (Submodule.subset_span (R := M.L.O) (s := (((Finset.univ.image Fr.e ∪ Finset.univ.image Fr.es) ∪
          G.image (rho Fr) : Finset V) : Set V)) (by simp : Fr.e a ∈ _))
      exact this
    · have := Submodule.smul_mem _ (⟨_, h2 a⟩ : M.L.O)
        (Submodule.subset_span (R := M.L.O) (s := (((Finset.univ.image Fr.e ∪ Finset.univ.image Fr.es) ∪
          G.image (rho Fr) : Finset V) : Set V)) (by simp : Fr.es a ∈ _))
      exact this
    · have hm : H.mkW Fr.f w ∈ Submodule.span M.L.O (G : Set (H.Wb Fr.f)) := hG.symm ▸ hwL
      have h3 := Submodule.mem_map_of_mem (f := (rho Fr).restrictScalars M.L.O) hm
      rw [← Submodule.span_image] at h3
      refine Submodule.span_mono ?_ h3
      rintro _ ⟨g, hg, rfl⟩
      exact Finset.mem_coe.2 (Finset.mem_union_right _ (Finset.mem_image_of_mem _ hg))
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
theorem exists_unit_smul {L : Submodule M.L.O (H.Wb Fr.f)} (hL : Fr.IsInner L)
    (x : ↥(H.perp (H.X Fr.f))) : ∃ c : E, IsUnit c ∧ H.mkW Fr.f (c • x) ∈ L := by
  obtain ⟨G, hG⟩ := hL.1
  let ψ : H.Wb Fr.f →ₗ[E] E := Submodule.liftQ _ (hl H (x : V) ∘ₗ (H.perp (H.X Fr.f)).subtype) (by
    intro w hw
    simp only [Submodule.mem_comap, Submodule.subtype_apply] at hw
    simp only [LinearMap.mem_ker, LinearMap.comp_apply, Submodule.subtype_apply, hl_apply]
    exact h_eq_zero_comm H (x.2 _ hw))
  have hψ : ∀ y : ↥(H.perp (H.X Fr.f)), ψ (H.mkW Fr.f y) = H.h y x := fun y => rfl
  obtain ⟨a, ha, hint⟩ := exists_fin M.L (G.image ψ)
  have hcF : algebraMap 𝒪[F] E a = algebraMap F E (a : F) := IsScalarTower.algebraMap_apply 𝒪[F] F E a
  have ha' : (a : F) ≠ 0 := fun h => ha (Subtype.ext h)
  have hc : IsUnit (algebraMap 𝒪[F] E a) := by rw [hcF]; exact (Ne.isUnit ha').map _
  have hcj : M.L.cj (algebraMap 𝒪[F] E a) = algebraMap 𝒪[F] E a := by rw [hcF]; exact M.L.cj.commutes _
  have key : ∀ z ∈ L, algebraMap 𝒪[F] E a * ψ z ∈ M.L.O := by
    intro z hz
    rw [← hG] at hz
    induction hz using Submodule.span_induction with
    | mem z hz => exact hint _ (Finset.mem_image_of_mem _ hz)
    | zero => simp
    | add z z' _ _ h h' => rw [map_add, mul_add]; exact M.L.O.add_mem h h'
    | smul o z _ h =>
      rw [LinearMap.map_smul_of_tower]
      show algebraMap 𝒪[F] E a * ((o : E) * ψ z) ∈ M.L.O
      rw [mul_left_comm]
      exact M.L.O.mul_mem o.2 h
  refine ⟨algebraMap 𝒪[F] E a, hc, (hL.2.1 _).2 fun y hy => ?_⟩
  show H.h (algebraMap 𝒪[F] E a • (x : V)) y ∈ M.L.O
  rw [H.h_smul_left, H.h_herm y (x : V), ← hcj, ← map_mul]
  have := key _ hy
  rw [hψ] at this
  exact cj_mem M.L this
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
theorem LamStd_span {L : Submodule M.L.O (H.Wb Fr.f)} (hL : Fr.IsInner L) :
    Submodule.span E (Fr.LamStd L : Set V) = ⊤ := by
  refine Submodule.eq_top_iff'.2 fun v => ?_
  have hmem : ∀ u ∈ Fr.LamStd L, u ∈ Submodule.span E (Fr.LamStd L : Set V) :=
    fun u hu => Submodule.subset_span hu
  have hp : Fr.prF v ∈ Submodule.span E (Fr.LamStd L : Set V) := by
    obtain ⟨c, hc, hcL⟩ := exists_unit_smul Fr hL ⟨Fr.prF v, prF_perp Fr v⟩
    have h1 := hmem _ (rho_mem Fr hcL)
    rw [rho_mkW, Submodule.coe_smul, prF_smul, prF_prF] at h1
    have h2 := Submodule.smul_mem _ (↑hc.unit⁻¹ : E) h1
    rwa [smul_smul, hc.val_inv_mul, one_smul] at h2
  have hv : v = (∑ a, H.h v (Fr.es a) • Fr.e a + ∑ a, H.h v (Fr.e a) • Fr.es a) + Fr.prF v := by
    simp only [FrameD.prF]; abel
  rw [hv]
  exact Submodule.add_mem _ (Submodule.add_mem _
    (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hmem _ (e_mem Fr L a)))
    (Submodule.sum_mem _ fun a _ => Submodule.smul_mem _ _ (hmem _ (es_mem Fr L a)))) hp
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
theorem term_lat {P : FPair H r} {d : Datum P} {t : Term V M r} (ht : IsTermOver P d t) :
    t.abelian₂.FG ∧ Submodule.span E (t.abelian₂ : Set V) = ⊤ := by
  obtain ⟨-, -, ⟨n, -, -, hn⟩, -⟩ := ht
  rw [hn]
  exact ⟨img_fg n (LamStd_fg P.A d.hL), img_span n (LamStd_span P.A d.hL)⟩
end GlobalTheory.TermLat
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.GenMass.Fibre
theorem termLat : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (p : PlF D) (d : LocNG.Datum (FP p)) (t : Loc.Term (Vp D p) (Z.M p) D.R.rS), LocNG.IsTermOver (FP p) d t → t.abelian₂.FG ∧ Submodule.span (D.s.atP p).Ep (t.abelian₂ : Set (Vp D p)) = ⊤ :=
  fun _ _ _ _ _ _ ht => GlobalTheory.TermLat.term_lat ht
end GlobalTheory.GenMass.Fibre
end
end
section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000
theorem _root_.GlobalTheory.T.localTermLattice_over_innerDatum_fg_span : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (p : PlF D) (d : LocNG.Datum (FP p)) (t : Loc.Term (Vp D p) (Z.M p) D.R.rS), LocNG.IsTermOver (FP p) d t → t.abelian₂.FG ∧ Submodule.span (D.s.atP p).Ep (t.abelian₂ : Set (Vp D p)) = ⊤ := by
  first | exact @GlobalTheory.GenMass.Fibre.termLat | exact GlobalTheory.GenMass.Fibre.termLat | (intros; apply GlobalTheory.GenMass.Fibre.termLat <;> assumption)
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.Full Formalism.L2.SG.TermLoc Formalism.L2.SG.RowsConc Formalism.L2.SG.NGCut Formalism.L2.SG.NGAnalytic Formalism.FourierDecayAlt GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical ENNReal
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.GenMass GlobalTheory.GenMass.Fibre
theorem solution : ∀ (D : D7) (Z : LocDat D) (FP : ∀ p : PlF D, LocNG.FPair (locH Z p) D.R.rS) (p : PlF D) (d : LocNG.Datum (FP p)) (t : Loc.Term (Vp D p) (Z.M p) D.R.rS), LocNG.IsTermOver (FP p) d t → t.abelian₂.FG ∧ Submodule.span (D.s.atP p).Ep (t.abelian₂ : Set (Vp D p)) = ⊤ := by
  exact GlobalTheory.T.localTermLattice_over_innerDatum_fg_span
