-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.LieExact.lie_exact_field
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T09:05:22.558404+00:00
-- url     : https://prove2.me/submissions/a6c80b8d-241a-44a6-a8e9-fc2c18413a38

import Mathlib
import Definitions.hex_37.hex_24.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EigLat
import Definitions.hex_8d.hex_19.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsCocharLie
import Definitions.hex_9c.hex_28.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsGrpPullback
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_GeometricallyConnectedOfIsPullbackOfSurjective
import Definitions.hex_93.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCompletionPointClosedPointMemOfSmooth
import Definitions.hex_ce.hex_85.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TorusExtensionTangentExact
import Theorems.hex_d9.hex_0c.Thm_GlobalTheory_CompanionTheory_Ar_LieExact_exists_lift_dual
import Theorems.hex_c2.hex_27.Thm_GlobalTheory_CompanionTheory_Ar_LieExact_one_comp_hom
import Theorems.hex_a6.hex_25.Thm_GlobalTheory_CompanionTheory_Ar_LieExact_isTanAt_iff
import Theorems.hex_a8.hex_4f.Thm_GlobalTheory_torusExtension_smooth_geometricallyConnected


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open scoped CategoryTheory.Obj
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.LieExact
namespace GlobalTheory.CompanionTheory.Ar.LieExact
theorem _root_.solution : ∀ (K : Type) [Field K] (G : Over (Sp K)) [GrpObj G] (τ : TorusExtension G), letI := τ.addCommGroup; letI := τ.grpB; ∀ (A : Type) [Field A] (c : K →+* A), (∀ v : epsAt (spMap c) ⟶ G, IsTanAt G _ v → (v ≫ τ.q = 1 ↔ ∃ w : epsAt (spMap c) ⟶ splitTorus (Sp K) τ.X, IsTanAt _ _ w ∧ w ≫ τ.i = v)) ∧ ∀ w : epsAt (spMap c) ⟶ τ.B, IsTanAt τ.B _ w → ∃ v : epsAt (spMap c) ⟶ G, IsTanAt G _ v ∧ v ≫ τ.q = w := by
  intro K _ G _ τ
  letI := τ.addCommGroup
  letI := τ.grpB
  intro A _ c
  have hq : IsMonHom τ.q := τ.q_hom
  have hi : IsMonHom τ.i := τ.i_hom
  refine ⟨fun v hv => ⟨fun h => ?_, ?_⟩, fun w hw => ?_⟩
  · have sq : v ≫ τ.q = toUnit _ ≫ η := h.trans Hom.one_def
    refine ⟨τ.isKernel.lift v (toUnit _) sq, ?_, τ.isKernel.lift_fst _ _ _⟩
    rw [isTanAt_iff]
    refine τ.isKernel.hom_ext ?_ (toUnit_unique _ _)
    rw [Category.assoc, τ.isKernel.lift_fst, one_comp_hom, (isTanAt_iff _ _ _).mp hv]
  · rintro ⟨w, -, rfl⟩
    rw [Category.assoc, τ.isKernel.w, ← Category.assoc, toUnit_unique (w ≫ toUnit _) (toUnit _),
      Hom.one_def]
  · obtain ⟨hs, -⟩ := GlobalTheory.torusExtension_smooth_geometricallyConnected G τ
    obtain ⟨x, hx1, hx2⟩ := exists_lift_dual τ.q.left A w.left
      (1 : Over.mk (spMap c) ⟶ G).left (by
        have h1 : ((1 : Over.mk (spMap c) ⟶ G) ≫ τ.q).left = (1 : Over.mk (spMap c) ⟶ τ.B).left := by
          rw [one_comp_hom]
        rw [Over.comp_left] at h1
        exact h1.trans hw.symm)
    refine ⟨Over.homMk x ?_, hx1, Over.OverMorphism.ext hx2⟩
    rw [← Over.w τ.q, ← Category.assoc, hx2, Over.w w]
end GlobalTheory.CompanionTheory.Ar.LieExact
