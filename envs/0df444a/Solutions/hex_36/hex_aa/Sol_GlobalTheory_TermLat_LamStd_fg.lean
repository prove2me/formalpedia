-- Prove2me | solution 1 for GlobalTheory.TermLat.LamStd_fg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-06T05:41:05.362692+00:00
-- url     : https://prove2.me/submissions/18596662-e21a-49d3-bac0-a245176773df

import Mathlib
import Definitions.hex_47.hex_78.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GlobSet
import Definitions.hex_76.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalTermLatticeOverInnerDatumFgSpan
import Theorems.hex_de.hex_2b.Thm_GlobalTheory_TermLat_e_mem
import Theorems.hex_68.hex_f6.Thm_GlobalTheory_TermLat_es_mem
import Theorems.hex_ba.hex_f6.Thm_GlobalTheory_TermLat_hyperbolicQuotientLift_mem_of_perp_mem
import Theorems.hex_cd.hex_32.Thm_GlobalTheory_TermLat_prF_prF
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
theorem rho_mem {L : Submodule M.L.O (H.Wb Fr.f)} {x : H.Wb Fr.f} (hx : x ∈ L) :
    rho Fr x ∈ Fr.LamStd L := by
  obtain ⟨y, rfl⟩ := Submodule.mkQ_surjective _ x
  exact hyperbolicQuotientLift_mem_of_perp_mem Fr y hx
end GlobalTheory.TermLat
end
end
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc GlobalTheory.Unfold GlobalTheory.LocOver GlobalTheory.GenMass
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TermLat
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.MainNotions.S.LocNG
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {V : Type} [AddCommGroup V] [Module E V]
variable {H : HermSp M V} {r : ℕ} (Fr : FrameD H r)
theorem solution {L : Submodule M.L.O (H.Wb Fr.f)} (hL : Fr.IsInner L) : (Fr.LamStd L).FG := by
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
