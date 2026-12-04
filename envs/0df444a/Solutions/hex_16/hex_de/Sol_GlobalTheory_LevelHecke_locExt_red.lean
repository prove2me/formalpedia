-- Prove2me | solution 1 for GlobalTheory.LevelHecke.locExt_red
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T14:02:38.373308+00:00
-- url     : https://prove2.me/submissions/371357cc-0998-4ce9-957d-9d5c2d46f305

import Mathlib
import Definitions.hex_34.hex_27.Def_Formalism_LocalToGlobal_GroupLattices_DownNaturalLevelZero
import Definitions.hex_6d.hex_12.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PRLocV
import Definitions.hex_cf.hex_79.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLocBases
import Definitions.hex_6e.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_GL6_PBwLcInt
import Definitions.hex_36.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GlESymmApply
import Theorems.hex_bf.hex_3d.Thm_GlobalTheory_LevelHecke_mem_loc
import Theorems.hex_36.hex_03.Thm_GlobalTheory_LevelHecke_le_loc
import Theorems.hex_48.hex_2f.Thm_GlobalTheory_LevelHecke_locExt_spec
import Theorems.hex_50.hex_b8.Thm_GlobalTheory_LevelHecke_locExt_coe
import Theorems.hex_8a.hex_6c.Thm_GlobalTheory_LevelHecke_locExt_add
import Theorems.hex_2a.hex_fa.Thm_GlobalTheory_LevelHecke_locExt_smul
import Theorems.hex_47.hex_47.Thm_Formalism_FrobeniusOrbits_Group_key
import Theorems.hex_1d.hex_2a.Thm_Formalism_FrobeniusOrbits_ThickOrbit_key


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LevelHecke
open Formalism.BasicNotions Formalism.L2.Forms Formalism.UG Formalism.L2.GlobalTheoryTheory.LocalLatticeBases NumberField IsDedekindDomain Matrix Classical
open scoped TensorProduct
variable {R V k : Type} [CommRing R] [AddCommGroup V] [Module R V] [Field k]
variable {W : Type} [AddCommGroup W] [Module k W]
namespace GlobalTheory.LevelHecke
theorem _root_.solution (res : R →+* k) (t : R) (hu : Unram res t) (M : Submodule R V) (pr : M →+ W)
    (hs : ∀ (a : R) z, pr (a • z) = res a • pr z) (hsurj : Function.Surjective pr)
    (hker : ∀ z, pr z = 0 ↔ z.1 ∈ RingHom.ker res • M) : Red res t (loc res M) (locExt res M pr) := by
  refine ⟨locExt_add res M pr hs, locExt_smul res M pr hs, fun w => ?_, fun x hx => ⟨fun h => ?_, ?_⟩⟩
  · obtain ⟨z, rfl⟩ := hsurj w
    exact ⟨z, le_loc res M z.2, locExt_coe res M pr hs z⟩
  · obtain ⟨s, hs0, h1⟩ := (mem_loc res M x).1 hx
    have h2 := locExt_spec res M pr hs x hx s h1
    rw [h, smul_zero, hker] at h2
    have key : ∀ z ∈ RingHom.ker res • M, ∃ y ∈ M, ∃ s, res s ≠ 0 ∧ s • z = t • y := by
      intro z hz
      refine Submodule.smul_induction_on hz (fun a ha m hm => ?_) ?_
      · obtain ⟨s, b, h3, h4⟩ := hu.2 a ha
        exact ⟨b • m, M.smul_mem _ hm, s, h3, by rw [smul_smul, smul_smul, h4]⟩
      · rintro a b ⟨y, hy, s, h3, h4⟩ ⟨y', hy', s', h3', h4'⟩
        refine ⟨s' • y + s • y', M.add_mem (M.smul_mem _ hy) (M.smul_mem _ hy'), s' * s,
          by rw [map_mul]; exact mul_ne_zero h3' h3, ?_⟩
        rw [smul_add, smul_add, mul_smul, h4, mul_comm, mul_smul, h4', smul_comm t s', smul_comm t s]
    obtain ⟨y, hy, s', h3, h4⟩ := key _ h2
    exact ⟨y, le_loc res M hy, s' * s, by rw [map_mul]; exact mul_ne_zero h3 hs0, by rw [mul_smul]; exact h4⟩
  · rintro ⟨y, hy, s, hs0, h⟩
    have h1 := locExt_smul res M pr hs s x hx
    rw [h, locExt_smul res M pr hs t y hy, hu.1, zero_smul] at h1
    exact (smul_eq_zero.1 h1.symm).resolve_left hs0
end GlobalTheory.LevelHecke
