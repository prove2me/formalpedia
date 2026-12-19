-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Num.LineCk.isFlagFrame_line
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-19T04:21:24.210652+00:00
-- url     : https://prove2.me/submissions/605338c3-46e6-43e5-99b4-ad1083236c6e

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_2f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChernClassOnFlagPairStatement
import Definitions.hex_24.hex_aa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LineBundleModelDegree
import Theorems.hex_e4.hex_90.Thm_GlobalTheory_CompanionTheory_Ar_Num_LineCk_lineBasis_repr
import Theorems.hex_18.hex_12.Thm_GroundTheory_Arith_SchemeCoh_ProjTwist_ext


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
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Num GlobalTheory.CompanionTheory.Ar.Num.LineCk
variable {O : Type*} [CommRing O] {Ω : Type*} [Field Ω] [Algebra O Ω]
  {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
namespace GlobalTheory.CompanionTheory.Ar.Num.LineCk
theorem _root_.solution (x : (Σ k, ι k) → Ω) (A : ChartBundle O (mseg x) 1 Ω) {u : Ω} (hu : u ≠ 0)
    {a : K → ℤ} (hA : IsLine O x u a A.lat) : IsFlagFrame x A (lineBasis hu) (fun _ => a) := by
  refine ⟨fun c hc i => ?_⟩
  ext t
  constructor
  · rintro ⟨v, hv, -, rfl⟩
    obtain ⟨r, hr, rfl⟩ := (hA c hc _).1 hv
    refine ⟨r, hr, ?_⟩
    rw [lineBasis_repr]
    show _ = r * chartMon x c a
    field_simp
  · rintro ⟨r, hr, rfl⟩
    refine ⟨r * (u * chartMon x c a), (hA c hc _).2 ⟨r, hr, rfl⟩, fun j hij => ?_, ?_⟩
    · exact absurd hij (by rw [Subsingleton.elim i j]; exact lt_irrefl j)
    · rw [lineBasis_repr]
      show _ = r * chartMon x c a
      field_simp
end GlobalTheory.CompanionTheory.Ar.Num.LineCk
