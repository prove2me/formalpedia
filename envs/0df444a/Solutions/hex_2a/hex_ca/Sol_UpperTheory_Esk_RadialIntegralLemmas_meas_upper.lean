-- Prove2me | solution 1 for UpperTheory.Esk.RadialIntegralLemmas.meas_upper
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T14:41:09.519603+00:00
-- url     : https://prove2.me/submissions/172d3d60-0b52-4dd7-94de-29382d39042e

import Definitions.hex_88.hex_52.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ConjNeOne
import Definitions.hex_6f.hex_85.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_RadialIntegralUnitCircleEq
import Definitions.hex_da.hex_6e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_ExistsFix
import Definitions.hex_3f.hex_73.Def_PositivityTheory_AutomorphicForms_PublishedInputs_JacquetLanglands_TorusKernels_DualNumberUnitMulDecomposition

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ENNReal NNReal ComplexConjugate
open UpperTheory UpperTheory.Esk UpperTheory.Esk.RadialIntegralLemmas
open UpperTheory.Esk
namespace UpperTheory.Esk.RadialIntegralLemmas
theorem _root_.solution : MeasurableSet {z : P | 0 < z.1.im} :=
  (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val)).measurableSet
end UpperTheory.Esk.RadialIntegralLemmas
