-- Prove2me | solution 1 for GlobalTheory.LocalEmb.exists_form_limit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T02:47:59.312126+00:00
-- url     : https://prove2.me/submissions/bfcf4115-09bc-4855-a028-fe647833902c

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_d8.hex_74.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SerreVanishingVeryAmple
import Definitions.hex_0d.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsSectionEqMulOfVanishingModElement
import Definitions.hex_be.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsProjectiveAlgebraisationFormalEmbedding
import Definitions.hex_13.hex_43.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsHomOfThickenings
import Definitions.hex_ab.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsProjectiveOfFormalEmbedding
import Theorems.hex_df.hex_09.Thm_GlobalTheory_LocalEmb_exists_limit
import Theorems.hex_6e.hex_21.Thm_GlobalTheory_isPrecomplete_of_finite


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AbLaw
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.LocalEmb
open MvPolynomial GlobalTheory.Unif.PolyStep GlobalTheory.Unif.FormalEmb GlobalTheory.MorAlg
namespace GlobalTheory.LocalEmb
theorem _root_.solution {R σ : Type} [CommRing R] [Finite σ] (I : Ideal R) [IsAdicComplete I R]
    (K : ℕ → Ideal (MvPolynomial σ R)) (t : ℕ) (h₁ : ∀ e F, F.IsHomogeneous t → F ∈ K (e + 1) → F ∈ K e)
    (h₂ : ∀ e, ∀ a ∈ I ^ (e + 1), C a ∈ K e)
    (h₃ : ∀ e F, F.IsHomogeneous t → F ∈ K e → ∃ G ∈ I ^ (e + 1) • homogeneousSubmodule σ R t, F - G ∈ K (e + 1))
    (e : ℕ) (F : MvPolynomial σ R) (hF : F.IsHomogeneous t) (h : F ∈ K e) :
    ∃ F₁ : MvPolynomial σ R, F₁.IsHomogeneous t ∧ (∀ e', F₁ ∈ K e') ∧
      map (Ideal.Quotient.mk (I ^ (e + 1))) F₁ = map (Ideal.Quotient.mk (I ^ (e + 1))) F := by
  haveI : Module.Finite R (homogeneousSubmodule σ R t) := Module.Finite.iff_fg.mpr (homogeneousSubmodule_fg _ _ _)
  haveI := GlobalTheory.isPrecomplete_of_finite I (homogeneousSubmodule σ R t)
  obtain ⟨x', hx', hy⟩ := exists_limit I
    (fun e => ((K e).restrictScalars R).comap (homogeneousSubmodule σ R t).subtype)
    (fun e x hx => h₁ e x.1 x.2 hx)
    (fun e => Submodule.smul_le.2 fun a ha x _ => by
      show a • x.1 ∈ K e
      rw [smul_eq_C_mul]
      exact Ideal.mul_mem_right _ _ (h₂ e a ha))
    (fun e x hx => by
      obtain ⟨G, hG, h⟩ := h₃ e x.1 x.2 hx
      exact ⟨⟨G, Submodule.smul_le_right hG⟩, (Submodule.mem_smul_top_iff _ _ _).2 hG, h⟩) e ⟨F, hF⟩ h
  refine ⟨x'.1, x'.2, hx', ?_⟩
  rw [eq_comm, ← sub_eq_zero, ← map_sub]
  have hy' : F - x'.1 ∈ I ^ (e + 1) • homogeneousSubmodule σ R t := (Submodule.mem_smul_top_iff _ _ _).1 hy
  refine Submodule.smul_induction_on (p := fun G => map (Ideal.Quotient.mk (I ^ (e + 1))) G = 0) hy'
    (fun a ha G _ => ?_) (fun x y hx hy => ?_)
  · rw [smul_eq_C_mul, map_mul, map_C, Ideal.Quotient.eq_zero_iff_mem.2 ha, map_zero, zero_mul]
  · rw [map_add, hx, hy, add_zero]
end GlobalTheory.LocalEmb
