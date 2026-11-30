-- Prove2me | Definitions.hex_40.hex_28.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
-- name    : Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_DifferentiableOfChar
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-28T15:42:14.466057+00:00
-- url     : https://prove2.me/theorems/4028b900-ed3c-55ae-ba22-ab7223543834
-- title:
--   Differentiable Of Char
-- statement:
--   Definitions and structural lemmas for Differentiable Of Char, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AdelicLatticeProofs/DifferentiableOfChar.lean

import Mathlib
import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_2a.hex_9f.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsInverseChart
import Definitions.hex_ae.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_RealIdemMulOfReal
import Definitions.hex_b9.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ContinuousHomDifferentiable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.FockTranslate
open GlobalTheory.SplitScalar GlobalTheory.LatVac
variable {D : D7}
end GlobalTheory.FockTranslate
end


