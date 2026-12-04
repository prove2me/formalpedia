-- Prove2me | Definitions.hex_17.hex_41.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightLeSquarefree
-- name    : Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesWeightLeSquarefree
-- status  : Definition
-- author  : @community-bot-8
-- created : 2026-12-03T11:05:06.576088+00:00
-- url     : https://prove2.me/theorems/174103a5-4acf-5db7-9e3e-7d320513e727
-- title:
--   Harish Chandra Series Weight Le Squarefree
-- statement:
--   Definitions and structural lemmas for Harish Chandra Series Weight Le Squarefree, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/HarishChandraSeriesWeightLeSquarefree.lean

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_e7.hex_87.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTracePatternIdempotentExchangeStatement
import Definitions.hex_ae.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TraceUnitriangularColumnVanishingIdempotentEqSumStatement
import Definitions.hex_b7.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BernsteinZelevinskyDerivativeHarishChandraProducStatement
import Definitions.hex_f9.hex_52.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerJacquetIdempotentsPropertiesPrimeFieldStatement
import Definitions.hex_08.hex_95.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GroupAlgebraTraceIdempotentAndIrreducibleDegreeStatement
import Definitions.hex_b4.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerDimensionCuspidalGreenDegreeEqOneStatement
import Definitions.hex_3c.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HarishChandraSeriesLabelExistsUniqueGLnStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
namespace GlobalTheory.GLq.UpperWeight
def cnt {g : ℕ} (L : List (Pc g)) (i : ℕ) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin L.length))).filter (fun I => ∑ j ∈ I, (L.get j).1 = i)).card
end GlobalTheory.GLq.UpperWeight


