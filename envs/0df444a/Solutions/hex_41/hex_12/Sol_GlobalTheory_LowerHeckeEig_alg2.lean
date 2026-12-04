-- Prove2me | solution 1 for GlobalTheory.LowerHeckeEig.alg2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T10:21:40.017823+00:00
-- url     : https://prove2.me/submissions/9f70bdd1-a31a-42c5-870b-d993dfd0f0c2

import Mathlib
import Definitions.hex_90.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsCoType
import Definitions.hex_3b.hex_71.Def_Formalism_LocalToGlobal_Columns_HeckeSp
import Definitions.hex_bd.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_BlockDetLowUEmb
import Definitions.hex_5b.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_UnramifiedHeightLatticeIndexIdentityStatement
import Definitions.hex_1f.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsFinsetRepsMaximalIdealMatrixModMulStatement
import Definitions.hex_f4.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerUnipotentDiagDoubleCosetRepresentativesStatement
import Definitions.hex_7e.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ParahoricBiTransformingLowerUnipotentDiagValueStatement
import Definitions.hex_8b.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CardFilterLowerHeckeRepsEqRelIndexPowStatement
import Definitions.hex_08.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_LowerBlockCoefficientIsSphericalHeckeEigen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory ValuativeRel Matrix GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.SmGL GlobalTheory.Doubling GlobalTheory.GLDoubling GlobalTheory.IndefiniteRowSideFullHecke.VolumeFlatSection GlobalTheory.ZonalCellDecomposition GlobalTheory.SatakeBound GlobalTheory.ParHecke GlobalTheory.LowerHecke
open Classical
open GlobalTheory GlobalTheory.LowerHeckeEig
namespace GlobalTheory.LowerHeckeEig
theorem _root_.solution (S P lam0 ξn ξm Q Sg : ℂ) (h1 : ξn ≠ 0) (h2 : ξm ≠ 0) (h3 : Q ≠ 0) (h4 : Sg ≠ 0)
    (h : S * (ξn * ξm * (Q * Sg)) = lam0 * (ξn * Q) * P) : S = lam0 * (ξm⁻¹ * P / Sg) := by
  have hnq : ξn * Q ≠ 0 := mul_ne_zero h1 h3
  field_simp
  apply mul_left_cancel₀ hnq
  linear_combination h
end GlobalTheory.LowerHeckeEig
