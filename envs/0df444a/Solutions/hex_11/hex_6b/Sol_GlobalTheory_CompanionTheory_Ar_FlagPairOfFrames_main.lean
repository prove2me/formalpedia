-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagPairOfFrames.main
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T13:57:32.264576+00:00
-- url     : https://prove2.me/submissions/267484d2-e681-45e1-9c7a-df31a81d6b4d

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_dd.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MonomialRatioIntegralModelStatement
import Definitions.hex_b8.hex_79.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlagpairOfFrames
import Definitions.hex_d2.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparison
import Theorems.hex_b5.hex_85.Thm_PositivityTheory_Xgn_t_flagpair_of_frames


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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagPairOfFrames
namespace GlobalTheory.CompanionTheory.Ar.FlagPairOfFrames
theorem _root_.solution : ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (Ω : Type) [Field Ω] [Algebra O Ω] (K : Type) [Fintype K] [DecidableEq K] (ι : K → Type) [∀ k, Fintype (ι k)] (x : (Σ k, ι k) → Ω) (ϖ : O), Irreducible ϖ → ∀ d : ℕ, IsModelOver (pointIdeal O x) d → ∀ (N : ℕ) (V : Type) [AddCommGroup V] [Module Ω V] (E E' : ChartBundle O (mseg x) N V), SameGeneric O x E E' → ∀ (w w' : Module.Basis (Fin N) Ω V) (b b' : Fin N → K → ℤ), IsFlagFrame x E w b → IsFlagFrame x E' w' b' → (∀ i j : Fin N, i < j → w.repr (w' i) j = 0) → SameGenericFibre ϖ E E' ∧ ∃ f g : Fin N → MRing ι O, IsFlagPair ϖ x E E' w w' b b' f g :=
  @PositivityTheory.Xgn.t_flagpair_of_frames
end GlobalTheory.CompanionTheory.Ar.FlagPairOfFrames
