-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.HodgeModel.DualPair.isVerticalDivisor_swap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T15:04:26.809861+00:00
-- url     : https://prove2.me/submissions/84e56b33-04c8-4be3-a4d4-0aa2ce238a2a

import Mathlib
import Definitions.hex_2e.hex_4d.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPreFamilyOfLatticeFamilyTwo
import Definitions.hex_1c.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsFlagIndependence
import Definitions.hex_83.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DualRevDualRev
import Definitions.hex_ac.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DualLatticeFlagFrameStatement
import Definitions.hex_57.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleFinitelyGeneratedStatement
import Definitions.hex_bc.hex_b2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleLatticeGeneratorsStatement
import Definitions.hex_e9.hex_5d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ChartBundleLocalGenerationStatement
import Definitions.hex_43.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsReversedDualBasisStatement
import Definitions.hex_9e.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReversedDualTriangularStatement
import Definitions.hex_a7.hex_1d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagPairChartBundleCompat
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.HodgeModel GlobalTheory.CompanionTheory.Ar.Num.HodgeModel.DualPair
open GroundTheory.Heights₂.Heights.NumbersDVR (IsVerticalDivisor ratDiv)
namespace GlobalTheory.CompanionTheory.Ar.Num.HodgeModel.DualPair
theorem _root_.solution {K : Type} [DecidableEq K] {ι : K → Type} {O : Type} [CommRing O]
    {P : Ideal (MvPolynomial (Σ k, ι k) O)} {ϖ : O} {b : K → ℤ} {f g : MvPolynomial (Σ k, ι k) O}
    (h : IsVerticalDivisor P ϖ b f g) : IsVerticalDivisor P ϖ (-b) g f where
  degrees := by
    obtain ⟨bf, bg, hf, hg, hb⟩ := h.degrees
    exact ⟨bg, bf, hg, hf, by rw [← hb]; funext k; simp⟩
  num_not_mem := h.den_not_mem
  den_not_mem := h.num_not_mem
  vertical W hW := h.vertical W (by
    intro h0; apply hW; simp only [ratDiv] at h0 ⊢; omega)
  unit_off_special W hp hPW hrel hϖ := by
    obtain ⟨u, v, hu, hv, h1⟩ := h.unit_off_special W hp hPW hrel hϖ
    exact ⟨v, u, hv, hu, by rw [← neg_sub]; exact P.neg_mem h1⟩
end GlobalTheory.CompanionTheory.Ar.Num.HodgeModel.DualPair
