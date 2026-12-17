-- Prove2me | Definitions.hex_f2.hex_9e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmpPairOfInputs
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmpPairOfInputs
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T23:39:26.667951+00:00
-- url     : https://prove2.me/theorems/f29e2f47-4fc0-58ce-8e07-e6d45a803243
-- title:
--   Cmp Pair Of Inputs
-- statement:
--   Definitions and structural lemmas for Cmp Pair Of Inputs, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/CmpPairOfInputs.lean

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_cd.hex_b2.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_HodgeComparisonCompatibility
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_TwistedHodgeTieCompareStatement
import Definitions.hex_09.hex_f1.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_RootModelComparisonLimitStatement
import Definitions.hex_2b.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RootFundamentalWeightDualityStatement
import Definitions.hex_68.hex_8a.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RealisationFibreProductCompatibleStatement
import Definitions.hex_6f.hex_86.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsoLineOnEquivalenceStatement
import Definitions.hex_0f.hex_69.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_BlockPullbackHermLineStatement
import Theorems.hex_df.hex_e6.Thm_GlobalTheory_FrameGen_Rel_refl
import Theorems.hex_d1.hex_18.Thm_GlobalTheory_FramedBaseChange_refl
import Theorems.hex_80.hex_28.Thm_GlobalTheory_JetSer_Related_refl
import Theorems.hex_92.hex_61.Thm_GlobalTheory_LocalQuad_HermClass_Congr_refl
import Theorems.hex_ba.hex_90.Thm_GlobalTheory_PolFibre_refl
import Theorems.hex_61.hex_cb.Thm_GlobalTheory_UU_PullB_refl
import Theorems.hex_30.hex_56.Thm_GlobalTheory_ZM_TMap_refl
import Theorems.hex_de.hex_dc.Thm_GroundTheory_Automorphic_HermitianForm_Isometric_refl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open scoped ComplexOrder
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PairTop
def relab {Ψ : Type} (π : Ψ ≃ Ψ) (N : ℕ) : Ψ × Fin N ≃ Ψ × Fin N := Equiv.prodCongr π (Equiv.refl _)
end GlobalTheory.CompanionTheory.Ar.Cmp.PairTop
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PairTop
end GlobalTheory.CompanionTheory.Ar.Cmp.PairTop
namespace GlobalTheory.CompanionTheory.Ar.Cmp.PairTop
end GlobalTheory.CompanionTheory.Ar.Cmp.PairTop


