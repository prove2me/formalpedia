-- Prove2me | Definitions.hex_4a.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSecondVariableRapidDecay
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFourierSecondVariableRapidDecay
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-03T11:08:51.440153+00:00
-- url     : https://prove2.me/theorems/4a7c501d-b450-5161-bf07-4cf4bd63ddd6
-- title:
--   Schwartz Fourier Second Variable Rapid Decay
-- statement:
--   Definitions and structural lemmas for Schwartz Fourier Second Variable Rapid Decay, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SchwartzFourierSecondVariableRapidDecay.lean

import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_ea.hex_57.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsDiagonalLagrangianInvariantForm
import Definitions.hex_f8.hex_71.Def_GroundTheory_AutomorphicForms_GL2_GJMatrixAdelic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Matrix TensorProduct FourierTransform
open MeasureTheory GroundTheory.Automorphic.GJMatrix
open scoped ContDiff
namespace GlobalTheory.FourierSndDecay
end GlobalTheory.FourierSndDecay


