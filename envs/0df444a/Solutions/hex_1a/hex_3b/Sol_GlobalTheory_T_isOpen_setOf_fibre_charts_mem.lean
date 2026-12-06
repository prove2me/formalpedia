-- Prove2me | solution 1 for GlobalTheory.T.isOpen_setOf_fibre_charts_mem
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T17:00:24.407284+00:00
-- url     : https://prove2.me/submissions/87ee18df-5d73-4f64-87d8-cc4f8cf66347

import Mathlib
import Definitions.hex_e9.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenSetOfChartsMem
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_c1.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsOpenSetOfChartsMemStatement
import Theorems.hex_4f.hex_65.Thm_GlobalTheory_ProjLineOpen_exists_of_cmap_eq
import Theorems.hex_3a.hex_2b.Thm_GlobalTheory_ProjLineOpen_isClosedMap_str
import Theorems.hex_24.hex_35.Thm_GlobalTheory_ProjLineOpen_range_cmap
import Theorems.hex_9c.hex_3a.Thm_GlobalTheory_ProjLineOpen_str_cmap
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option autoImplicit false
set_option maxHeartbeats 1000000

section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG lbPow LBIso)
open GlobalTheory.ProjFrac GlobalTheory.QCoh.Qcqs
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] (N : ℕ)
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG lbPow LBIso)
open GlobalTheory.ProjFrac GlobalTheory.QCoh.Qcqs
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] (N : ℕ)
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG lbPow LBIso)
open GlobalTheory.ProjFrac GlobalTheory.QCoh.Qcqs
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] (N : ℕ)
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite MvPolynomial
open ReciprocityTheory.ChartRestriction.G.Semi (LB res pullU)
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp spMap PSpace resG lbPow LBIso)
open GlobalTheory.ProjFrac GlobalTheory.QCoh.Qcqs
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.ProjSpace
variable (R : Type) [CommRing R] (N : ℕ)
end GlobalTheory.ProjSpace
end
end
section
noncomputable section
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory.ProjLineOpen GlobalTheory.ProjSpace
theorem GlobalTheory.isOpen_setOf_charts_mem (R : Type) [CommRing R] (Y : Scheme.{0}) (g₀ g₁ : Sp (Polynomial R) ⟶ Y)
    (hg : spMap (algebraMap (Polynomial R) (Localization.Away (Polynomial.X : Polynomial R))) ≫ g₀ =
      spMap (Polynomial.aeval (IsLocalization.Away.invSelf (Polynomial.X : Polynomial R) :
        Localization.Away (Polynomial.X : Polynomial R))).toRingHom ≫ g₁)
    (W : Y.Opens) :
    IsOpen {τ : Sp R | ∀ x : Sp (Polynomial R), spMap (algebraMap R (Polynomial R)) x = τ →
      g₀ x ∈ W ∧ g₁ x ∈ W} := by
  set O : Set (PSpace R 1) := cmap R 0 '' (g₀ ⁻¹ᵁ W : Set _) ∪ cmap R 1 '' (g₁ ⁻¹ᵁ W : Set _) with hOdef
  have hO : IsOpen O := ((cmap R 0).isOpenEmbedding.isOpenMap _ (g₀ ⁻¹ᵁ W).isOpen).union
    ((cmap R 1).isOpenEmbedding.isOpenMap _ (g₁ ⁻¹ᵁ W).isOpen)
  have hgu : ∀ u, g₀ (spMap (algebraMap (Polynomial R) (Localization.Away (Polynomial.X : Polynomial R))) u) =
      g₁ (spMap (Polynomial.aeval (IsLocalization.Away.invSelf (Polynomial.X : Polynomial R) :
        Localization.Away (Polynomial.X : Polynomial R))).toRingHom u) := fun u => congrArg (fun φ => φ u) hg
  have key : {τ : Sp R | ∀ x : Sp (Polynomial R), spMap (algebraMap R (Polynomial R)) x = τ →
      g₀ x ∈ W ∧ g₁ x ∈ W} = (PSpace.str R 1 '' Oᶜ)ᶜ := by
    ext τ
    simp only [Set.mem_setOf_eq, Set.mem_compl_iff, Set.mem_image, not_exists, not_and]
    constructor
    · intro H q hq hτ
      obtain ⟨i, hi⟩ := exists_mem_chart R 1 q
      rw [← SetLike.mem_coe, ← range_cmap R i] at hi
      obtain ⟨x, rfl⟩ := hi
      have hx := (str_cmap R i x).symm.trans hτ
      refine hq ?_
      fin_cases i
      · exact Or.inl ⟨x, (H x hx).1, rfl⟩
      · exact Or.inr ⟨x, (H x hx).2, rfl⟩
    · intro H x hx
      have c0 : cmap R 0 x ∈ O := by
        by_contra hc; exact H _ hc ((str_cmap R 0 x).trans hx)
      have c1 : cmap R 1 x ∈ O := by
        by_contra hc; exact H _ hc ((str_cmap R 1 x).trans hx)
      constructor
      · rcases c0 with ⟨x', hx', e⟩ | ⟨x', hx', e⟩
        · rw [← (cmap R 0).isOpenEmbedding.injective e]; exact hx'
        · obtain ⟨u, rfl, rfl⟩ := exists_of_cmap_eq R e.symm
          show _ ∈ W
          rw [hgu]; exact hx'
      · rcases c1 with ⟨x', hx', e⟩ | ⟨x', hx', e⟩
        · obtain ⟨u, rfl, rfl⟩ := exists_of_cmap_eq R e
          show _ ∈ W
          rw [← hgu]; exact hx'
        · rw [← (cmap R 1).isOpenEmbedding.injective e]; exact hx'
  rw [key]
  exact (isClosedMap_str R _ hO.isClosed_compl).isOpen_compl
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
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
set_option maxHeartbeats 1000000
theorem solution : ∀ (R : Type) [CommRing R] (Y : Scheme.{0}) (g₀ g₁ : Sp (Polynomial R) ⟶ Y), spMap (algebraMap (Polynomial R) (Localization.Away (Polynomial.X : Polynomial R))) ≫ g₀ = spMap (Polynomial.aeval (IsLocalization.Away.invSelf (Polynomial.X : Polynomial R) : Localization.Away (Polynomial.X : Polynomial R))).toRingHom ≫ g₁ → ∀ (W : Y.Opens), IsOpen {τ : Sp R | ∀ x : Sp (Polynomial R), spMap (algebraMap R (Polynomial R)) x = τ → g₀ x ∈ W ∧ g₁ x ∈ W} := by
  first | exact @GlobalTheory.isOpen_setOf_charts_mem | exact GlobalTheory.isOpen_setOf_charts_mem | (intros; apply GlobalTheory.isOpen_setOf_charts_mem <;> assumption)
