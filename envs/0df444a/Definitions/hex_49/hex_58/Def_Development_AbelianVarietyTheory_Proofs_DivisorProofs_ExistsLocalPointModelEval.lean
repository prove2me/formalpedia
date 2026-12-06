-- Prove2me | Definitions.hex_49.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalPointModelEval
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalPointModelEval
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-05T23:00:25.051016+00:00
-- url     : https://prove2.me/theorems/49586617-340d-5b0a-92ad-69030408af1d
-- title:
--   Exists Local Point Model Eval
-- statement:
--   Definitions and structural lemmas for Exists Local Point Model Eval, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsLocalPointModelEval.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_83.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocPt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open scoped Classical
namespace GlobalTheory.FinComm.Surj
variable {F : Type} [Field F] [NumberField F]
noncomputable def adAt (v : Pl F) (a : Fv F v) : AF F := LinearMap.inr F (Ainf F) (Af F) (singleFin v a)
end GlobalTheory.FinComm.Surj


