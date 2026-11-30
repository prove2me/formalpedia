-- Prove2me | solution 1 for PositivityTheory.ThKEnd.Two.int_indep
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T16:32:17.111046+00:00
-- url     : https://prove2.me/submissions/7a08d19d-b48d-43ff-8928-501ef76e35e9

import Mathlib
import Definitions.hex_ae.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsIsFundamentalDomain
import Definitions.hex_47.hex_92.Def_Development_WeilBound_ThetaLifts_EigenvalueEndgame_SignatureSplitting_RightOfFd
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_eb.hex_d9.Thm_Formalism_MainNotions_FamP_Large_mono
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open PositivityTheory PositivityTheory.ThKEnd PositivityTheory.ThKEnd.Two
open MeasureTheory
open scoped Pointwise ENNReal
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G] {Γ : Subgroup G}
variable [LocallyCompactSpace G] [SecondCountableTopology G] [T2Space G]
omit [T2Space G]
namespace PositivityTheory.ThKEnd.Two
theorem _root_.solution [Countable Γ] {μ μ' : Measure G} [μ.IsHaarMeasure] [μ'.IsHaarMeasure] {𝓕 𝓕' : Set G}
    (h : IsFundamentalDomain Γ 𝓕 μ) (h' : IsFundamentalDomain Γ 𝓕' μ') (h1 : μ 𝓕 = 1) (h1' : μ' 𝓕' = 1) {f : G → ℂ}
    (hf : ∀ γ ∈ Γ, ∀ x, f (γ * x) = f x) : ∫ u in 𝓕, f u ∂μ = ∫ u in 𝓕', f u ∂μ' := by
  have e := Measure.isMulLeftInvariant_eq_smul μ μ'
  set c := Measure.haarScalarFactor μ μ'
  have h2 : IsFundamentalDomain Γ 𝓕' μ := h'.mono (by rw [e]; exact Measure.smul_absolutelyContinuous)
  have h3 := h.measure_eq h2
  rw [h1, e, Measure.smul_apply, h1', ENNReal.smul_def, smul_eq_mul, mul_one] at h3
  have h4 : μ = μ' := by rw [e, ENNReal.coe_eq_one.1 h3.symm, one_smul]
  subst h4
  exact h.setIntegral_eq h2 fun γ x => hf γ γ.2 x
end PositivityTheory.ThKEnd.Two
