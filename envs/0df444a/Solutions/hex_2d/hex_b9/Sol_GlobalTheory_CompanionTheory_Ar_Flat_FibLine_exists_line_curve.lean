-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FibLine.exists_line_curve
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T11:26:34.602514+00:00
-- url     : https://prove2.me/submissions/4d11dbeb-ccf8-4600-9719-96eb29659fd1

import Mathlib
import Definitions.hex_fd.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LevelSectionsExactKernelLocusOpen
import Definitions.hex_47.hex_28.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsSplitGaussChars
import Definitions.hex_3f.hex_53.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ProjectiveLinePlaceTrivialOnConstants
import Definitions.hex_47.hex_6f.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenericCentreSpecializes
import Theorems.hex_06.hex_3c.Thm_GlobalTheory_CompanionTheory_Ar_Flat_FibLine_line_deg
import Theorems.hex_88.hex_e4.Thm_GlobalTheory_CompanionTheory_Ar_Flat_OrderAt_ne_zero
import Theorems.hex_0d.hex_8d.Thm_GlobalTheory_CompanionTheory_Ar_Flat_ProjectiveLinePlaces_coordTie_charts
import Theorems.hex_bc.hex_54.Thm_GlobalTheory_CompanionTheory_Ar_Lat_exists_line
import Theorems.hex_e1.hex_bc.Thm_GlobalTheory_CompanionTheory_Ar_Lat_isVB_line
import Theorems.hex_fe.hex_49.Thm_GlobalTheory_CompanionTheory_Ar_ProjCoord_eq_zero_of_dehom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.Flat.FibLine
open ProjectiveLinePlaces Crv.Inhab
attribute [local instance] MvPolynomial.gradedAlgebra
namespace GlobalTheory.CompanionTheory.Ar.Flat.FibLine
theorem _root_.solution (o : Type) [CommRing o] [IsDomain o] (k : Type) [Field k] [Algebra o k] (ϖ : o)
    (hϖ : algebraMap o k ϖ = 0) :
    ∃ ξ : Spec (CommRingCat.of (FractionRing (MvPolynomial (Fin 1) o))) ⟶
        Proj (MvPolynomial.homogeneousSubmodule (Option (Fin 1)) o), IsCptGen ξ ∧
      ∃ Γ : FibreCurve ξ (algebraMap o _ ϖ), ∀ d : ℕ, ∃ L : Lat ξ (FractionRing (MvPolynomial (Fin 1) o)),
        L.IsVB 1 ⊤ ∧ (∀ n : ℤ, Γ.HasDeg L n ↔ n = d) ∧ (d ≠ 0 → ¬ NumTrivMod L (algebraMap o _ ϖ)) := by
  have hi := IsFractionRing.injective (MvPolynomial (Fin 1) o) (FractionRing (MvPolynomial (Fin 1) o))
  have hx : ∀ c : Option (Fin 1), algebraMap (MvPolynomial (Fin 1) o)
      (FractionRing (MvPolynomial (Fin 1) o)) (c.elim 1 MvPolynomial.X) ≠ 0 := fun c => by
    rw [map_ne_zero_iff _ hi]
    cases c with
    | none => exact one_ne_zero
    | some j => exact MvPolynomial.X_ne_zero j
  have hinj : ∀ (d : ℕ) (g : MvPolynomial (Option (Fin 1)) o), g.IsHomogeneous d →
      MvPolynomial.aeval (fun j : Option (Fin 1) => algebraMap (MvPolynomial (Fin 1) o)
        (FractionRing (MvPolynomial (Fin 1) o)) (j.elim 1 MvPolynomial.X)) g = 0 → g = 0 := fun d g hg h => by
    exact ProjCoord.eq_zero_of_dehom hg ((map_eq_zero_iff _ hi).1
      ((MvPolynomial.aeval_algebraMap_apply _ _ g).symm.trans h))
  obtain ⟨ξ, hT, e⟩ := coordTie_charts _ hx none hinj (fun a => by
    have key : ∀ p : MvPolynomial (Fin 1) o, algebraMap _ (FractionRing (MvPolynomial (Fin 1) o)) p ∈
        Algebra.adjoin o (Set.range fun j : Option (Fin 1) =>
          algebraMap (MvPolynomial (Fin 1) o) (FractionRing (MvPolynomial (Fin 1) o))
            (j.elim 1 MvPolynomial.X) /
          algebraMap (MvPolynomial (Fin 1) o) (FractionRing (MvPolynomial (Fin 1) o)) 1) := by
      intro p
      induction p using MvPolynomial.induction_on with
      | C r =>
        rw [← MvPolynomial.algebraMap_eq, ← IsScalarTower.algebraMap_apply]
        exact Subalgebra.algebraMap_mem _ r
      | add p q hp hq =>
        rw [map_add]
        exact add_mem hp hq
      | mul_X p i hp =>
        rw [map_mul]
        exact mul_mem hp (Algebra.subset_adjoin ⟨some i, by simp⟩)
    obtain ⟨u, v, hv, rfl⟩ := IsFractionRing.div_surjective (A := MvPolynomial (Fin 1) o) a
    have h0 := (map_ne_zero_iff _ hi).2 (nonZeroDivisors.ne_zero hv)
    exact ⟨_, key u, _, key v, h0, div_mul_cancel₀ _ h0⟩)
  obtain ⟨Γ, hΓ⟩ := line_deg _ hx hinj ξ hT.gen e k ϖ hϖ
  refine ⟨ξ, hT.gen, Γ, fun d => ?_⟩
  obtain ⟨L, hL⟩ := Lat.exists_line hT d
  refine ⟨L, Lat.isVB_line hT hL, hΓ d L hL, fun hd h => hd ?_⟩
  exact_mod_cast ((hΓ d L hL 0).1 (h Γ)).symm
end GlobalTheory.CompanionTheory.Ar.Flat.FibLine
