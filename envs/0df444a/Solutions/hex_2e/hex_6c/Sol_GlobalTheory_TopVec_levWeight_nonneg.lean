-- Prove2me | solution 1 for GlobalTheory.TopVec.levWeight_nonneg
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:55:20.606228+00:00
-- url     : https://prove2.me/submissions/094f0e05-b225-4849-b9a2-8b79eb52f1a1

import Mathlib
import Definitions.hex_8e.hex_d3.Def_Development_AbelianVarietyTheory_Definitions_Jets_ImportsAlt
import Definitions.hex_e5.hex_cb.Def_Formalism_HermitianCurvature_HerGenC
import Definitions.hex_61.hex_7c.Def_Formalism_HermitianCurvature_HermitianCurvatureProofs_CutLimE
import Definitions.hex_d9.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MeasurePreservingSnocMeasurableEquiv
import Definitions.hex_30.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_TopDensityBigCellEqProdLevelWeightsMulTopFormStatement
import Definitions.hex_ed.hex_80.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelModuleFormEqIntegralOfCompactCoeffStatement
import Definitions.hex_3d.hex_60.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroFormDiagonalBigCellImEqZeroStatement
import Definitions.hex_57.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_AestronglyMeasurableTopVectorSmoothCoefficientStatement
import Definitions.hex_10.hex_47.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HsInnerSelfEqNormSq
import Definitions.hex_df.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_LevelZeroFormEqBigCellIntegralTopDensityCompact
import Theorems.hex_09.hex_31.Thm_Formalism_FourierDecayAlt_P_JCx2_rb_zWeight_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.FourierDecayAlt Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.TopVec Filter Topology MeasureTheory
open GlobalTheory GlobalTheory.TopVec
namespace GlobalTheory.TopVec
theorem _root_.solution (P : M.Par) (j : ℕ) (t : ℂ) : 0 ≤ KB.levW P j t := by
  unfold KB.levW
  split_ifs
  · exact Formalism.FourierDecayAlt.P.JCx2.rb_zWeight_nonneg _ _ _ _
  · positivity
end GlobalTheory.TopVec
