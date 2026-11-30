-- Prove2me | Definitions.hex_23.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSpecialUnitary
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRationalSpecialUnitary
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-11-29T11:36:52.585139+00:00
-- url     : https://prove2.me/theorems/2310dcac-9c05-52c3-a2d6-720b9992ca49
-- title:
--   Exists Rational Special Unitary
-- statement:
--   Definitions and structural lemmas for Exists Rational Special Unitary, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRationalSpecialUnitary.lean

import Mathlib
import Definitions.hex_e8.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarProd
import Definitions.hex_f3.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SignatureUnitaryLatticeFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField Matrix Filter Topology
open scoped TensorProduct ENNReal
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdLat GlobalTheory.Published GlobalTheory.TamUnf
noncomputable section
namespace GlobalTheory.TamUnf.RatEx
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]
end GlobalTheory.TamUnf.RatEx


