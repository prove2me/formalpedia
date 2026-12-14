-- Prove2me | Definitions.hex_56.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftRealLineDerivative
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaLiftRealLineDerivative
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-14T05:46:32.627532+00:00
-- url     : https://prove2.me/theorems/56c71462-2966-5b7a-935d-355201a2320d
-- title:
--   Theta Lift Real Line Derivative
-- statement:
--   Definitions and structural lemmas for Theta Lift Real Line Derivative, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaLiftRealLineDerivative.lean

import Mathlib
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_ac.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaLiftTransferStatement
import Definitions.hex_8f.hex_56.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsNotIsConstTerm
import Definitions.hex_2b.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealMultLiftDividedPowersStatement
import Definitions.hex_55.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CountConjIdealEqCountStatement
import Definitions.hex_b4.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeApproximationUpwardIdeleStatement
import Definitions.hex_83.hex_74.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ArchEmbeddingConjByAdelicStatement
import Definitions.hex_26.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RealLineContinuousStatement
import Definitions.hex_4e.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffOfPartialDerivativeClosureStatement
import Definitions.hex_fb.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ListProdUpdateConjugateStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability
open scoped ContDiff
noncomputable section
namespace GlobalTheory.ThKAutV.Smooth
attribute [local instance] Matrix.linftyOpNormedRing Matrix.linftyOpNormedAlgebra
end GlobalTheory.ThKAutV.Smooth


