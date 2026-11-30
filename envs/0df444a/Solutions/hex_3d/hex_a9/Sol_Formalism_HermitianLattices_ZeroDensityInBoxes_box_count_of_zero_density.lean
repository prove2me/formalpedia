-- Prove2me | solution 1 for Formalism.HermitianLattices.ZeroDensityInBoxes.box_count_of_zero_density
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-24T07:48:42.071798+00:00
-- url     : https://prove2.me/submissions/93a18ffd-043b-4437-a548-d9f873ee5d65

import Mathlib
import Definitions.hex_04.hex_5b.Def_Formalism_GL3MeanSquares_ZeroDensityBox
import Definitions.hex_b5.hex_74.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_TailFinal
import Definitions.hex_bc.hex_08.Def_Formalism_GL3MeanSquares_GenusMeanAsymptotics_JacobiCharacterSums_CountFinal
import Definitions.hex_26.hex_fa.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_BoxCountOfZeroDensity
import Theorems.hex_52.hex_bf.Thm_Formalism_HermitianLattices_Ext_PrimitiveCharacterCasts_boxCountHyp_of_zeroDensityBox


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.HermitianLattices Formalism.HermitianLattices.ZeroDensityInBoxes
namespace Formalism.HermitianLattices.ZeroDensityInBoxes
theorem _root_.solution : BoxCountOfZD := fun h =>
  Formalism.HermitianLattices.Ext.PrimitiveCharacterCasts.boxCountHyp_of_zeroDensityBox h
end Formalism.HermitianLattices.ZeroDensityInBoxes
