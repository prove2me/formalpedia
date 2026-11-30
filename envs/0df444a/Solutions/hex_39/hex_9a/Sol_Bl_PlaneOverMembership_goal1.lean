-- Prove2me | solution 1 for Bl.PlaneOverMembership.goal1
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T09:25:59.805451+00:00
-- url     : https://prove2.me/submissions/383b6e75-d3ab-4312-b7e8-97052eef7df8

import Mathlib
import Definitions.hex_26.hex_d3.Def_Formalism_LocalToGlobal_ExponentGrids_ScaledCoordinatesValuationLemma
import Definitions.hex_77.hex_1c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneqMean
import Definitions.hex_95.hex_65.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SizeMu
import Definitions.hex_b7.hex_35.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_SecondComplementParameterBounds
import Definitions.hex_f8.hex_ca.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ProdFormula
import Definitions.hex_25.hex_fe.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_ValBasic
import Definitions.hex_2f.hex_98.Def_Formalism_PairingDivisors_PairingDivisorProofs_Height
import Definitions.hex_ce.hex_f3.Def_Formalism_PairingDivisors_PairingDivisorProofs_SumValuationNat
import Definitions.hex_66.hex_6a.Def_Formalism_PairingDivisors_PairingDivisorProofs_ValAdd
import Definitions.hex_59.hex_15.Def_Formalism_TowerValuationBounds_TowerValuationProofs_SumAdditiveCharacterEqZero
import Definitions.hex_10.hex_6a.Def_Formalism_SizeWindowBrackets_LcvBaseChange
import Definitions.hex_88.hex_c9.Def_Formalism_QuotientMetricDivisors_PassageScaleFree
import Definitions.hex_f6.hex_af.Def_Formalism_QuotientMetricDivisors_HermitianTwistDivisors_TheoremDivIneq
import Definitions.hex_eb.hex_69.Def_Formalism_SizeWindowBrackets_SlopesHypothesisFinitePlaces
import Definitions.hex_44.hex_c2.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DiscreteSpanOfLinIndep
import Definitions.hex_18.hex_f8.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtGram
import Definitions.hex_4d.hex_8b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_MuChar
import Definitions.hex_66.hex_4c.Def_Formalism_SizeWindowBrackets_ChainSlopeWindows_WeightedMeanLemmaNeedsDegree
import Definitions.hex_89.hex_c1.Def_Formalism_QuotientMetricDivisors_ProdFormula
import Definitions.hex_b7.hex_91.Def_Formalism_QuotientMetricDivisors_DualMu
import Definitions.hex_10.hex_61.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DegSupermodZ
import Definitions.hex_af.hex_15.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_ExistsSmulMemOfFinrankEq
import Definitions.hex_b4.hex_4c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FinSup
import Definitions.hex_27.hex_7c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SatBasic
import Definitions.hex_65.hex_16.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_RatioMax
import Definitions.hex_56.hex_bd.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_DegSupermod
import Definitions.hex_3f.hex_3c.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNStep
import Definitions.hex_e5.hex_29.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_SlopeIneq
import Definitions.hex_13.hex_a3.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PolygonSlopeSum
import Definitions.hex_4e.hex_6b.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HNSlopes
import Definitions.hex_57.hex_b7.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_ShiftInvariance
import Definitions.hex_99.hex_4a.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Duality
import Definitions.hex_ed.hex_86.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PiSumForallInsertOnly
import Definitions.hex_54.hex_10.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Example
import Definitions.hex_f0.hex_f5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_PlaceSplit
import Definitions.hex_2c.hex_7d.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_GramBlock
import Definitions.hex_02.hex_5f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_RescaleCovol
import Definitions.hex_d1.hex_fb.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_TwistFinrankEq
import Definitions.hex_94.hex_99.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_HtImage
import Definitions.hex_77.hex_9f.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_Rerealize
import Definitions.hex_1a.hex_c5.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_QuotRealize
import Definitions.hex_a9.hex_46.Def_Formalism_HarderNarasimhan_HarderNarasimhanProofs_FrameLinearAlgebraFirst
import Definitions.hex_05.hex_83.Def_Formalism_HarderNarasimhan_StatementFrame
import Definitions.hex_84.hex_b6.Def_Formalism_LatticeSlopes_ExistsSaturatedSlopeEqMuMax
import Definitions.hex_fb.hex_2e.Def_Formalism_CorankShare_CorankShareProofs_LayerCakeFormula
import Definitions.hex_f9.hex_6a.Def_Formalism_CorankShare_CorankShareProofs_SumNormSqLeHilbertSchmidt
import Definitions.hex_a6.hex_3e.Def_Formalism_HarderNarasimhan_StatementFrameF
import Definitions.hex_7a.hex_4a.Def_Lemmata_PlaneOverMembership_PlOverOfMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
section
namespace Bl.PlaneOverMembership
open NumberField IsDedekindDomain
private theorem plOver_of_mem {K : Type} [Field K] [NumberField K] {g : ℕ} (hg : 0 < g)
    (w : HeightOneSpectrum (𝓞 K)) (h : (g : 𝓞 K) ∈ w.asIdeal) : Formalism.DivisionValues.PlOver g w := by
  classical
  have hc : ((g : 𝓞 K) : K) = (g : K) := by simp
  have hg0 : (g : 𝓞 K) ≠ 0 := by exact_mod_cast hg.ne'
  have hJ : (Ideal.span {(g : 𝓞 K)} : Ideal (𝓞 K)) ≠ 0 := by
    rwa [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
  have hm : Associates.mk (Ideal.span {(g : 𝓞 K)}) ≠ 0 := by rwa [ne_eq, Associates.mk_eq_zero]
  have h1 : 1 ≤ (Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {(g : 𝓞 K)})).factors := by
    rw [← Associates.prime_pow_dvd_iff_le hm w.associates_irreducible, pow_one,
      Associates.mk_le_mk_iff_dvd, Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact h
  unfold Formalism.DivisionValues.PlOver Formalism.DivisionValues.vw
  rw [← hc, ← FractionalIdeal.coeIdeal_span_singleton, FractionalIdeal.count_coe K _ hJ]
  exact_mod_cast h1
end Bl.PlaneOverMembership
end

set_option autoImplicit false
open Bl Bl.PlaneOverMembership
open NumberField IsDedekindDomain
namespace Bl.PlaneOverMembership
theorem _root_.solution :
  Formalism.AtG.FinitePlaceLiesOverPrime := by
  intro K _ _
  refine ⟨fun w => Ideal.absNorm (Ideal.under ℤ w.asIdeal), fun w => ?_⟩
  have : NeZero w.asIdeal := ⟨w.ne_bot⟩
  have hp : (Ideal.absNorm (Ideal.under ℤ w.asIdeal)).Prime := Nat.absNorm_under_prime w.asIdeal
  exact ⟨hp, plOver_of_mem hp.pos w (Int.absNorm_under_mem w.asIdeal)⟩
end Bl.PlaneOverMembership
