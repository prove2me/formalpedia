-- Prove2me | solution 1 for PositivityTheory.Xgn.A_rootnum_dual.pull_dual
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-19T04:11:45.953713+00:00
-- url     : https://prove2.me/submissions/f1c0fc86-47fb-4c06-bbe0-29631fce876f

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_0c.hex_44.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_ClassListMapDomainPerm
import Definitions.hex_34.hex_40.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PPairCocycle
import Definitions.hex_12.hex_14.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_PScalarQuotient
import Definitions.hex_cd.hex_66.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_OfSteps
import Definitions.hex_3b.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_LocallyFreeFiniteProjectiveBaseChange
import Definitions.hex_5e.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagDifferenceStatement
import Definitions.hex_9b.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericBundleChainStatement
import Definitions.hex_c3.hex_f4.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_SameGenericFlagComparisonStatement
import Definitions.hex_5c.hex_72.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ChartBundleBaseExtensionStatement
import Definitions.hex_c8.hex_a8.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XBundleOfFamily
import Definitions.hex_20.hex_d6.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullLine
import Definitions.hex_8b.hex_f2.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XPullPreserve
import Definitions.hex_43.hex_11.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlagframeDual
import Definitions.hex_74.hex_69.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XRootnumDual
import Theorems.hex_10.hex_eb.Thm_PositivityTheory_Xgn_A_rootnum_dual_dual_closure
import Theorems.hex_b1.hex_8f.Thm_P2M_GroundTheory_Heights__Heights_Inter_RatioField_map_mem_8496003472e3
import Theorems.hex_59.hex_c3.Thm_PositivityTheory_Xgn_A_pull_line_map_mem
import Theorems.hex_a0.hex_ed.Thm_PositivityTheory_Xgn_A_pull_preserve_below_ne
import Theorems.hex_7c.hex_fc.Thm_PositivityTheory_Xgn_t_bundle_of_family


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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_rootnum_dual
variable {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] {Ω : Type} [Field Ω]
  [Algebra O Ω] {K : Type} [Fintype K] [DecidableEq K] {ι : K → Type} [∀ k, Fintype (ι k)]
  {x : (Σ k, ι k) → Ω} {N : ℕ} {V : Type} [AddCommGroup V] [Module Ω V]
  {V₁ : Type} [AddCommGroup V₁] [Module Ω V₁] {β : V →ₗ[Ω] V₁ →ₗ[Ω] Ω}
namespace PositivityTheory.Xgn.A_rootnum_dual
theorem _root_.solution {E : ChartBundle O (mseg x) N V} {F : ChartBundle O (mseg x) N V₁}
    (hD : IsDualLat O x β E.lat F.lat) {K' : Type} [Fintype K'] {ι' : K' → Type}
    [∀ k, Fintype (ι' k)] {z : (Σ k, ι' k) → Ω} {EB : ChartBundle O (mseg (joinCoord x z)) N V}
    {FB : ChartBundle O (mseg (joinCoord x z)) N V₁} (hE : IsPull O x z E EB)
    (hF : IsPull O x z F FB) : IsDualLat O (joinCoord x z) β EB.lat FB.lat := by
  refine ⟨hD.1, fun s hs w => ?_⟩
  have hx := A_pull_preserve.below_ne x z s hs
  rw [hE s hs, hF s hs]
  exact dual_closure _ _ (fun a ha => A_pull_line.map_mem (AlgHom.id O Ω) x z s hs a ha) _
    (((t_bundle_of_family O Ω K ι x N V).2 E).2 _ hx) β hD.1 _ (hD.2 _ hx) w
end PositivityTheory.Xgn.A_rootnum_dual
