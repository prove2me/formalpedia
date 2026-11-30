-- Prove2me | solution 1 for PositivityTheory.Xgn.A_pull_flagpair.vertical_join
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:50:51.393509+00:00
-- url     : https://prove2.me/submissions/3ca3b8b6-30f4-4922-a4ff-bf47ead36cbe

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_96.hex_88.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PVerticalDivisorJoinPullback
import Definitions.hex_1b.hex_17.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_FlagFrameBaseExtensionStatement
import Definitions.hex_f3.hex_7b.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullFlagpair
import Theorems.hex_8a.hex_3e.Thm_PositivityTheory_Xgn_A_pull_flagpair_joinCoord_eq
import Theorems.hex_35.hex_41.Thm_PositivityTheory_Xgn_A_pull_flagpair_pullDeg_sub
import Theorems.hex_03.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_GradedFrameCharacterisation_proof_fb2253ef6956
import Theorems.hex_d4.hex_9c.Thm_P2M_GroundTheory_Heights__Heights_NumbersDVR_VerticalDivisorJoinPullback_proof_b2e75662dd36


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial GlobalTheory.CompanionTheory.Ar.Num GroundTheory.Heights₂.Heights.NumbersDVR
open ReciprocityTheory.ChartRestriction.G.Geo (ChartBundle chartRing)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.NumbersDVR.Bundles (mseg mcIdeal chartMon joinCoord bcCoord pullDeg liftVar fnField ck rootNum SameGeneric LatLE IsPull IsPullBC IsSubQuot QuotIso IsFrobPres FlagModel modelDeg)
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_pull_flagpair
namespace PositivityTheory.Xgn.A_pull_flagpair
theorem _root_.solution (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (ϖ : O)
    {Ω : Type} [Field Ω] [Algebra O Ω]
    {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
    {K' : Type} [Fintype K'] [DecidableEq K'] {ι' : K' → Type} [∀ k, Fintype (ι' k)]
    (x : (Σ k, ι k) → Ω) (z : (Σ k, ι' k) → Ω) (b b' : K → ℤ) (f g : MRing ι O)
    (h : IsVerticalDivisor (pointIdeal O x) ϖ (b - b') f g) :
    IsVerticalDivisor (pointIdeal O (joinCoord x z)) ϖ
      (pullDeg (K' := K') b - pullDeg (K' := K') b') (rename (liftVar ι') f) (rename (liftVar ι') g) := by
  rw [joinCoord_eq, pullDeg_sub]
  exact VerticalDivisorJoinPullback.proof O ϖ Ω K ι K' ι' x z (b - b') f g h
end PositivityTheory.Xgn.A_pull_flagpair
