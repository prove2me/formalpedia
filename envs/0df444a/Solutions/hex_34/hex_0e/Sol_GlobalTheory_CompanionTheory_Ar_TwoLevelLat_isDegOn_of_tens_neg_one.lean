-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.TwoLevelLat.isDegOn_of_tens_neg_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T10:17:19.37505+00:00
-- url     : https://prove2.me/submissions/3e765904-bdc6-425e-a581-91e599419edf

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualRevDualRev
import Definitions.hex_16.hex_6e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeFlagCmTypeDegree
import Theorems.hex_58.hex_d5.Thm_GlobalTheory_CompanionTheory_Ar_TwoLevelLat_tens_neg_one_eq
import Theorems.hex_a9.hex_e8.Thm_GlobalTheory_CompanionTheory_Ar_TwoLevelLat_chart_ne_zero
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField MvPolynomial ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Num.HodgeModel
open GroundTheory.Heights₂.Heights.NumbersDVR (pointIdeal segreVec IsFlagFrame IsFlagPair SameGenericFibre IsModelOver divCycle)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg fnField)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.TwoLevelLat
noncomputable section
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {E : Type} [AddCommGroup E] [Module Ω E]
variable {K : Type} [Fintype K] {J : K → Type}
namespace GlobalTheory.CompanionTheory.Ar.TwoLevelLat
theorem _root_.solution {Λ Λ' : Lat ξ Ω} {T : Set (Cpt ξ)} (hΛ : ∀ q ∈ T, Λ' q = Λ q)
    {y : (Σ k, J k) → Ω} {a : K → ℤ} {e : Ω}
    (h : (Lat.tens (fun _ : Unit => Λ) fun _ => (-1 : ℤ)).IsDegOn Set.univ y a e) :
    Λ'.IsDegOn T y (-a) e⁻¹ :=
  ⟨inv_ne_zero h.1, fun q hq c hc => by
    rw [hΛ q hq, tens_neg_one_eq Λ q (smul_ne_zero (chart_ne_zero hc a) h.1) (h.2 q trivial c hc)]
    have hx : ((∏ k, y ⟨k, c k⟩ ^ a k) • e)⁻¹ = (∏ k, y ⟨k, c k⟩ ^ (-a) k) • e⁻¹ := by
      simp only [smul_eq_mul, Pi.neg_apply, zpow_neg, mul_inv, Finset.prod_inv_distrib]
    rw [hx]⟩
end GlobalTheory.CompanionTheory.Ar.TwoLevelLat
