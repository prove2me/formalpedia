-- Prove2me | Definitions.hex_1b.hex_8d.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceShift
-- name    : Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_CuspidalNormBounds_SliceShift
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-12-19T01:40:29.53018+00:00
-- url     : https://prove2.me/theorems/1b8d8be3-667f-52a0-907a-8c02d4d93158
-- title:
--   Slice Shift
-- statement:
--   Definitions and structural lemmas for Slice Shift, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/Convolution/BlockHeckeSlices/CuspidalNormBounds/SliceShift.lean

import Definitions.hex_33.hex_f9.Def_Development_AutomorphicArithmetic_Foundations_Convolution_BlockHeckeSlices_DatCons
import Definitions.hex_b3.hex_0c.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasDerivAtTorusTranslate
import Definitions.hex_93.hex_bb.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_SliceTensors_PSliceA
import Definitions.hex_e3.hex_83.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdeleModuleDetDiagUnitsPosIdele
import Definitions.hex_f3.hex_78.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SplitCentreDerivativeLieAction
import Definitions.hex_6c.hex_a0.Def_GroundTheory_AutomorphicForms_CuspidalDiscreteness_CuspFormsHeight
import Theorems.hex_13.hex_42.Thm_GlobalTheory_GKExtLevel_lev

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory NumberField IsDedekindDomain GlobalTheory.CuspRep GlobalTheory.CompanionTheory.CTFin
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction UpperTheory.V.Cm
namespace UpperTheory.ConvolutionTheory.BW
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {r s : ℕ}
def aV (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (r s : ℕ) (v : ℝ) : GA E (r + s) :=
  lev (Ad E) r s (zt E r v, 1)
end UpperTheory.ConvolutionTheory.BW


