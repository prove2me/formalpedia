-- Prove2me | solution 1 for GlobalTheory.TorusExtChar.fn_ext_val
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:04:18.933557+00:00
-- url     : https://prove2.me/submissions/9654d2ec-c7eb-48a8-bc8d-bb1640b19d1e

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_10.hex_4f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_LBPull
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_46.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ConstOfNormPeriodic
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorusExtensionComplexPointsEqCharacters
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.TorusExtChar
open CubeValues SymmetricSemicharacter FrameValue
namespace GlobalTheory.TorusExtChar
theorem _root_.solution {U : (Sp ℂ).Opens} {a b : Γ(Sp ℂ, U)}
    (h : ⊤ ≤ (𝟙 (Sp ℂ)) ⁻¹ᵁ U → valAt' (𝟙 (Sp ℂ)) U a = valAt' (𝟙 (Sp ℂ)) U b) : a = b := by
  by_cases hU : ⊤ ≤ (𝟙 (Sp ℂ)) ⁻¹ᵁ U
  · have e := h hU
    obtain rfl : U = ⊤ := top_le_iff.1 hU
    rw [valAt', valAt', dif_pos hU, dif_pos hU, valAt, valAt] at e
    have e' := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso (CommRingCat.of ℂ)).hom).1 e
    have r : ∀ a : Γ(Sp ℂ, ⊤), ((𝟙 (Sp ℂ) : Sp ℂ ⟶ Sp ℂ).appLE ⊤ ⊤ hU).hom a = a := fun a =>
      congrArg (fun q => q.hom a) ((Sp ℂ).presheaf.map_id (Opposite.op ⊤))
    exact (r a).symm.trans (Eq.trans e' (r b))
  · refine fn_ext fun x hx => (hU fun y _ => ?_).elim
    obtain rfl : x = y := Subsingleton.elim (α := PrimeSpectrum ℂ) x y
    exact hx
end GlobalTheory.TorusExtChar
