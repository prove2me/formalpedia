-- Prove2me | solution 1 for GroundTheory.ProfCoh.bijective_compactDualityMap_of_level
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T12:52:02.115474+00:00
-- url     : https://prove2.me/submissions/eae25435-0ba9-40e1-8869-d201c547863c

import Mathlib
import Definitions.hex_c3.hex_6c.Def_GroundTheory_ProfiniteCohomology_PoincarePairs
import Definitions.hex_fd.hex_36.Def_GroundTheory_ProfiniteCohomology_CohomologicalDimension_SubsingletonCohomologyOfPrimaryOfFinite
import Definitions.hex_b6.hex_48.Def_GroundTheory_ProfiniteCohomology_PoitouTate_Primary
import Theorems.hex_b0.hex_b5.Thm_GroundTheory_ProfCoh_nsmul_dualRep_eq_zero_of_nsmul
import Theorems.hex_32.hex_84.Thm_GroundTheory_ProfCoh_tensorHom_dualRepPost_dualEvalPairing
import Theorems.hex_3b.hex_5d.Thm_GroundTheory_ProfCoh_bijective_dualRepPost
import Theorems.hex_f4.hex_e3.Thm_GroundTheory_ProfCoh_bijective_compactCohomologyResMap_of_comp_eq_id
import Theorems.hex_c6.hex_cd.Thm_GroundTheory_ProfCoh_compactCohomologyResMap_compactCupRes
import Theorems.hex_67.hex_c5.Thm_GroundTheory_ProfCoh_compactCupRes_compactCohomologyResMap
import Theorems.hex_b8.hex_6a.Thm_GroundTheory_ProfCoh_compactDualityMap_apply
import Theorems.hex_01.hex_4a.Thm_GroundTheory_ProfCoh_nsmul_compactCohomologyRes_eq_zero
import Theorems.hex_a4.hex_ed.Thm_GroundTheory_ProfCoh_zmodToQZ_zmodOfQZ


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
open GroundTheory GroundTheory.ProfCoh
open CategoryTheory MonoidalCategory
universe u
attribute [local instance 2000] Rep.hV2
variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {ι : Type u} {Hv : ι → Type u} [∀ v, Group (Hv v)] [∀ v, TopologicalSpace (Hv v)]
  [∀ v, IsTopologicalGroup (Hv v)] (φ : ∀ v, Hv v →ₜ* G)
variable {N q : ℕ} [NeZero N] [NeZero q] (D Dq : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep D]
  [IsDiscreteRep Dq] (j : Dq ⟶ D) (t : compactCohomologyRes φ D 3 →+ ZMod N)
  (tq : compactCohomologyRes φ Dq 3 →+ ZMod q)
  (M : Rep.{u} (ULift.{u} ℤ) G) [IsDiscreteRep M] [Finite M]
namespace GroundTheory.ProfCoh
theorem _root_.solution
    (htj : ∀ z, zmodToQZ N (t ((compactCohomologyResMap φ j 3).hom z)) = zmodToQZ q (tq z))
    (hD : Nonempty (D ≃+ ZMod N)) (hDq : Nonempty (Dq ≃+ ZMod q)) (hj : Function.Injective j.hom)
    (hM : ∀ m : M, q • m = 0) {r s : ℕ} (h : r + s = 3)
    (hq : Function.Bijective (compactDualityMap φ Dq h tq M)) :
    Function.Bijective (compactDualityMap φ D h t M) := by
  have hJ := bijective_dualRepPost D Dq j M hD hDq hj hM
  set e := Rep.isoOfBijective (dualRepPost D Dq j M) hJ
  have hJc : Function.Bijective (compactCohomologyResMap φ (dualRepPost D Dq j M) s).hom :=
    bijective_compactCohomologyResMap_of_comp_eq_id φ e.hom e.inv e.hom_inv_id e.inv_hom_id s
  have key : ∀ x y', zmodToQZ N (compactDualityMap φ D h t M x
      ((compactCohomologyResMap φ (dualRepPost D Dq j M) s).hom y')) =
        zmodToQZ q (compactDualityMap φ Dq h tq M x y') := by
    intro x y'
    rw [compactDualityMap_apply, compactDualityMap_apply,
      compactCupRes_compactCohomologyResMap φ (dualEvalPairing D M) (dualEvalPairing Dq M ≫ j)
        (dualRepPost D Dq j M) (𝟙 M) (tensorHom_dualRepPost_dualEvalPairing D Dq j M),
      cohomologyMap_id, ModuleCat.id_apply, ← compactCohomologyResMap_compactCupRes, htj]
  have hkill : ∀ y : compactCohomologyRes φ (dualRep Dq M) s, q • y = 0 :=
    nsmul_compactCohomologyRes_eq_zero φ (nsmul_dualRep_eq_zero_of_nsmul hM) s
  refine ⟨fun x₁ x₂ hx => hq.1 (AddMonoidHom.ext fun y' => zmodToQZ_injective ?_), fun χ => ?_⟩
  · rw [← key, ← key, hx]
  · let F : compactCohomologyRes φ (dualRep Dq M) s →+ QZ :=
      ((zmodToQZ N).comp χ).comp (compactCohomologyResMap φ (dualRepPost D Dq j M) s).hom.toAddMonoidHom
    have hF : ∀ y', q • F y' = 0 := fun y' => by rw [← map_nsmul, hkill, map_zero]
    obtain ⟨x, hx⟩ := hq.2 (zmodOfQZ F hF)
    refine ⟨x, AddMonoidHom.ext fun y => ?_⟩
    obtain ⟨y', rfl⟩ := hJc.2 y
    apply zmodToQZ_injective (n := N)
    rw [key, hx, zmodToQZ_zmodOfQZ]
    rfl
end GroundTheory.ProfCoh
