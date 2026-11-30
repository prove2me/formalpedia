-- Prove2me | solution 1 for GlobalTheory.ArcThetaSpaces.exists_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T10:28:03.528402+00:00
-- url     : https://prove2.me/submissions/bdae6329-ddab-48b7-9632-71beda8932f2

import Mathlib
import Definitions.hex_79.hex_e5.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HasArcDataIff
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_97.hex_ec.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_ArcDictExpZeroSection
import Definitions.hex_00.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_ArchimedeanThetaValues_IsFShiftZeroIff
import Definitions.hex_4a.hex_92.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_SectionsEquivAnArcTheta
import Definitions.hex_68.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_ThetaFamilyOrigin_ExistsBasisOfIsField
import Definitions.hex_58.hex_30.Def_Development_AbelianVarietyTheory_Proofs_ToricGeometry_TopLePreimageOfValAtNeZero
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_f5.hex_62.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MemThetaShiftZero
import Theorems.hex_f9.hex_21.Thm_GlobalTheory_ArcThetaSpaces_eq_zero_of_val
import Theorems.hex_62.hex_b0.Thm_GlobalTheory_Conv_coe_expandConv
import Theorems.hex_8f.hex_6f.Thm_GlobalTheory_Conv_coe_expandConvLaurent
import Theorems.hex_23.hex_c0.Thm_GlobalTheory_Conv_evLoc_algebraMap
import Theorems.hex_0f.hex_09.Thm_GlobalTheory_Conv_expandConv_u
import Theorems.hex_fd.hex_1d.Thm_GlobalTheory_PowSec_exists_indep_sections
import Theorems.hex_6c.hex_2a.Thm_GlobalTheory_powFn_powSecMk
import Theorems.hex_ae.hex_7f.Thm_GlobalTheory_powFn_secCast
import Theorems.hex_e8.hex_e6.Thm_GlobalTheory_powFn_secMul
import Theorems.hex_af.hex_71.Thm_GlobalTheory_powFn_secOfFn
import Theorems.hex_d2.hex_d2.Thm_GlobalTheory_powFn_secPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Conv.coe_expandConv
attribute [local simp] GlobalTheory.Conv.coe_expandConvLaurent
attribute [local simp] GlobalTheory.Conv.evLoc_algebraMap
attribute [local simp] GlobalTheory.Conv.expandConv_u
attribute [local simp] GlobalTheory.powFn_powSecMk
attribute [local simp] GlobalTheory.powFn_secCast
attribute [local simp] GlobalTheory.powFn_secMul
attribute [local simp] GlobalTheory.powFn_secOfFn
attribute [local simp] GlobalTheory.powFn_secPow



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.ArcPts
open scoped CategoryTheory.Obj LaurentSeries PowerSeries
noncomputable section
open GlobalTheory GlobalTheory.ArcThetaSpaces
open TwistedTheta
variable {P : Out.PolAV (Sp ℂ)} {g : ℕ} {u : HolUnif P.A P.L g} {Hm : Matrix (Fin g) (Fin g) ℂ} {χ : u.Λ → ℂ}
namespace GlobalTheory.ArcThetaSpaces
theorem _root_.solution (hT : Out.GlobalSectionsRankAlgClosed) (h₁ : ∀ s, ∃ θ, u.IsThetaFn Hm χ 1 θ ∧ u.IsFnPow 1 s θ) :
    ∃ θ, u.IsThetaFn Hm χ 1 θ ∧ θ ≠ 0 := by
  obtain ⟨β, hβ⟩ := PowSec.exists_indep_sections hT P 1 le_rfl
  have i₀ : Fin (1 ^ P.g) := ⟨0, by simp⟩
  by_contra hne
  push_neg at hne
  have h0 : ∀ i j, (β i).f j = 0 := fun i j => eq_zero_of_val u _ _ fun z hz => by
    obtain ⟨θ, h, h'⟩ := h₁ (β i)
    rw [h' j z hz, hne θ h, Pi.zero_apply, zero_mul]
  exact one_ne_zero (congrFun (hβ 1 fun j => by simp [h0]) i₀)
end GlobalTheory.ArcThetaSpaces
