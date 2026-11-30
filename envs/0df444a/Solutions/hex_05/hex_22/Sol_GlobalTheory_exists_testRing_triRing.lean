-- Prove2me | solution 1 for GlobalTheory.exists_testRing_triRing
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-24T22:57:40.449724+00:00
-- url     : https://prove2.me/submissions/b1e2ca9f-3f05-4c3c-a74a-e59afaa3fdf2

import Mathlib
import Definitions.hex_c8.hex_2a.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_UnivFrame
import Definitions.hex_50.hex_16.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ReducedFiniteTypeIffTestRing
import Definitions.hex_10.hex_ad.Def_Formalism_LocalToGlobal_ProjectiveLattices_AllTest
import Definitions.hex_d4.hex_86.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsLieBasis
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_11.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsTriangularFrameRingOverTestRing
import Theorems.hex_75.hex_56.Thm_GlobalTheory_exists_testRing_universal_partially_invertible

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Frames
open GlobalTheory
namespace GlobalTheory
theorem _root_.solution :
    ∀ (K : Type) [Field K] (J : Type) [Fintype J] (m : J → ℕ) (p : TRing K), ∃ (A : TRing K) (π : p.R →ₐ[K] A.R) (X : ∀ τ, Matrix (Fin (m τ)) (Fin (m τ)) A.R) (s : (A.R)ˣ), TriRing m π X s := by
  intro K _ J _ m p
  classical
  obtain ⟨A, π, x, hx, hu⟩ := exists_testRing_universal_partially_invertible K
    (Option (Σ τ : J, {q : Fin (m τ) × Fin (m τ) // q.2 ≤ q.1}))
    (fun o => o.elim True fun z => z.2.1.1 = z.2.1.2) p
  refine ⟨A, π, fun τ => Matrix.of fun i j => if h : j ≤ i then x (some ⟨τ, ⟨(i, j), h⟩⟩) else 0,
    (hx none trivial).unit, ?_, ?_, ?_⟩
  · intro τ i
    simp only [Matrix.of_apply, le_refl, dif_pos]
    exact hx _ rfl
  · intro τ i j hij
    exact dif_neg (not_le.2 hij)
  · intro T _ _ ψ g a hg1 hg2
    obtain ⟨k, ⟨hk1, hk2⟩, hk3⟩ := hu T ψ (fun o => o.elim (a : T) fun z => g z.1 z.2.1.1 z.2.1.2) (by
      rintro (_ | ⟨τ, ⟨i, j⟩, h⟩) hD
      · exact a.isUnit
      · obtain rfl : i = j := hD
        exact hg1 τ i)
    refine ⟨k, ⟨hk1, fun τ => ?_, hk2 none⟩, ?_⟩
    · ext i j
      simp only [Matrix.map_apply, Matrix.of_apply]
      by_cases h : j ≤ i
      · rw [dif_pos h]
        exact hk2 _
      · rw [dif_neg h, map_zero, hg2 τ i j (not_le.1 h)]
    · rintro k' ⟨h1, h2, h3⟩
      refine hk3 k' ⟨h1, ?_⟩
      rintro (_ | ⟨τ, ⟨i, j⟩, h⟩)
      · exact h3
      · have := congrFun (congrFun (h2 τ) i) j
        simp only [Matrix.map_apply, Matrix.of_apply, dif_pos h] at this
        exact this
end GlobalTheory
