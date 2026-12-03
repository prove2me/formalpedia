-- Prove2me | solution 1 for GlobalTheory.EmbPull.exists_pow_mul_extend
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T07:06:31.400687+00:00
-- url     : https://prove2.me/submissions/f7aae42a-03f3-48e3-a171-063f5e7ee207

import Mathlib
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_38.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_IsThetaPtOverOfSubsingleton
import Definitions.hex_06.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsNonvanishing
import Definitions.hex_cf.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_IsLocalizedModuleResBasicOpenOfQcqs
import Definitions.hex_69.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsSegreCoordinates
import Definitions.hex_7e.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ThetaEmbeddingSectionsBaseChangeAffine
import Theorems.hex_0a.hex_bc.Thm_GlobalTheory_IrreducibleGeneralizations_main
import Theorems.hex_64.hex_aa.Thm_GlobalTheory_LBGerm_gs_pow
import Theorems.hex_a3.hex_21.Thm_GlobalTheory_MulFinite_gs_pow
import Theorems.hex_65.hex_4f.Thm_GlobalTheory_PushInv_exists_lift
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj TensorProduct
open GlobalTheory.ZM
noncomputable section
open GlobalTheory GlobalTheory.EmbPull
open ReciprocityTheory.ChartRestriction.G.Out VVRank TopologicalSpace
variable {X Y Y' : Scheme.{0}} {L : LB X} {K : Type} [Fintype K]
namespace GlobalTheory.EmbPull
theorem _root_.solution [IsAffine Y] (f : Γ(Y, ⊤)) (d : Γ((Y.basicOpen f).toScheme, ⊤)) :
    ∃ (m : ℕ) (d₀ : Γ(Y, ⊤)), (Y.basicOpen f).ι.appTop.hom d₀ = (Y.basicOpen f).ι.appTop.hom (f ^ m) * d := by
  have main : ∀ (Z : Scheme.{0}) (i : Z ⟶ Y) [IsOpenImmersion i], i.opensRange = Y.basicOpen f → ∀ d : Γ(Z, ⊤),
      ∃ (m : ℕ) (d₀ : Γ(Y, ⊤)), i.appTop.hom d₀ = i.appTop.hom (f ^ m) * d := fun Z i _ hi d => by
    obtain ⟨c, hc⟩ := PushInv.exists_lift i (Y.basicOpen f) hi.ge ⊤ le_top d
    obtain ⟨m, d₀, hd₀⟩ := exists_eq_pow_mul_of_isAffineOpen Y ⊤ (isAffineOpen_top _) f c
    have hd : resG Y (Y.basicOpen_le f) d₀ = resG Y (Y.basicOpen_le f) f ^ m * c := hd₀
    refine ⟨m, d₀, fn_ext fun z _ => ?_⟩
    have hz : (𝟙 Z ≫ i) z ∈ Y.basicOpen f := hi.le ⟨z, rfl⟩
    have q := congrArg (gs (𝟙 Z ≫ i) z (Y.basicOpen f)) hd
    rw [gs_res _ z _ hz, gs_mul _ z _ hz, LBGerm.gs_pow _ z _ hz, gs_res _ z _ hz, hc _ _ z hz,
      ← LBGerm.gs_pow _ z ⊤ trivial] at q
    have k : ∀ a, gs (𝟙 Z) z ⊤ (i.appTop.hom a) = gs (𝟙 Z ≫ i) z ⊤ a := fun a => gs_pull (𝟙 Z) i z ⊤ trivial a
    rw [gs_mul _ z ⊤ trivial, k, k, q]
  exact main _ _ (Scheme.Opens.opensRange_ι _) d
end GlobalTheory.EmbPull
