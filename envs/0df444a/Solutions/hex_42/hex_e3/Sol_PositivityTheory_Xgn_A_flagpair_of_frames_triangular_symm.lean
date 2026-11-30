-- Prove2me | solution 1 for PositivityTheory.Xgn.A_flagpair_of_frames.triangular_symm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T13:21:10.162623+00:00
-- url     : https://prove2.me/submissions/3635292e-93b5-4d6c-b0ed-3d2a255034d6

import Mathlib
import Definitions.hex_d0.hex_18.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_TrivFlagMod
import Definitions.hex_8d.hex_29.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_FlagMinor
import Definitions.hex_64.hex_5f.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_PluckerCoord
import Definitions.hex_dd.hex_46.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MonomialRatioIntegralModelStatement
import Definitions.hex_0d.hex_c2.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_StatementsBundles
import Definitions.hex_44.hex_da.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_SameGenericSymm
import Definitions.hex_b8.hex_79.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_XFlagpairOfFrames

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
open PositivityTheory PositivityTheory.Xgn PositivityTheory.Xgn.A_flagpair_of_frames
variable {Ω : Type*} [Field Ω] {V : Type*} [AddCommGroup V] [Module Ω V] {N : ℕ}
namespace PositivityTheory.Xgn.A_flagpair_of_frames
theorem _root_.solution (w w' : Module.Basis (Fin N) Ω V)
    (h : ∀ i j : Fin N, i < j → w.repr (w' i) j = 0) :
    ∀ i j : Fin N, i < j → w'.repr (w i) j = 0 := by
  have hM : (w.toMatrix w').BlockTriangular id := fun i j hij => h j i hij
  have hMN : w.toMatrix w' * w'.toMatrix w = 1 := Module.Basis.toMatrix_mul_toMatrix_flip w w'
  haveI : Invertible (w.toMatrix w') := ⟨w'.toMatrix w, Module.Basis.toMatrix_mul_toMatrix_flip w' w, hMN⟩
  have hinv : (w.toMatrix w')⁻¹ = w'.toMatrix w := Matrix.inv_eq_right_inv hMN
  have hN : (w'.toMatrix w).BlockTriangular id := hinv ▸ Matrix.blockTriangular_inv_of_blockTriangular hM
  intro i j hij
  exact hN hij
end PositivityTheory.Xgn.A_flagpair_of_frames
