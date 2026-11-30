-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.WAxis.aeval_psIn_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T10:44:29.288553+00:00
-- url     : https://prove2.me/submissions/7825cfb8-0dfe-450b-84e3-994a6303ecb5

import Mathlib
import Definitions.hex_42.hex_4d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SqMap
import Definitions.hex_c4.hex_8f.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FBIdSy
import Definitions.hex_1e.hex_ce.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThetaSwapFirstTwo
import Definitions.hex_b7.hex_8c.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_FrRatio
import Definitions.hex_d8.hex_72.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AdjointRelationGeneratorCorr
import Theorems.hex_08.hex_6f.Thm_Formalism_MainNotions_ModuliIntegralCharts_H1_FBIdPh_cc_psTrunc
import Theorems.hex_ed.hex_9a.Thm_GlobalTheory_EigenSplit_coe_eigenBaseChangeEquiv_tmul
import Theorems.hex_43.hex_78.Thm_ReciprocityTheory_ChartRestriction_G_TB_LogPf_CZ_pt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.EigenSplit.coe_eigenBaseChangeEquiv_tmul



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.FrGauge GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.WAxis
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Conj Formalism.L2.Pj
open Formalism.MainNotions.ModuliIntegralCharts.H1 Formalism.MainNotions.ModuliIntegralCharts.H1.GermD Formalism.MainNotions.ModuliIntegralCharts.H1.GermFun Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdSy Formalism.MainNotions.ModuliIntegralCharts.H1.FBIdJet
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ (PS Pt ev pt comp1)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
variable {S : Type} [CommRing S] {d : ℕ}
namespace GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.WAxis
theorem _root_.solution (m : ℕ) (i : Fin 2) (ψ : Fin 2 × Fin d → MvPolynomial (Fin 1 × Fin d) S)
    (h : ∀ l, ψ (i, l) = 0) (f : PS S 1 d) (hf : MvPowerSeries.constantCoeff f = 0) :
    MvPolynomial.aeval ψ (psIn d m ![i] f) = 0 := by
  have e : (ψ ∘ fun p : Fin 1 × Fin d => ((![i] : Fin 1 → Fin 2) p.1, p.2)) = 0 := by
    funext p
    obtain ⟨k, l⟩ := p
    simpa using h l
  rw [psIn, MvPolynomial.aeval_rename, e, MvPolynomial.aeval_zero, FBIdPh.cc_psTrunc, hf, map_zero]
end GlobalTheory.CompanionTheory.Ar.Flat.FrGauge.WAxis
