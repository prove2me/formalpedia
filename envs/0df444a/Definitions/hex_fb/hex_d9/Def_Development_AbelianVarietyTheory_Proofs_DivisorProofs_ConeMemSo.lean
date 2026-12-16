-- Prove2me | Definitions.hex_fb.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMemSo
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeMemSo
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-16T17:13:10.552+00:00
-- url     : https://prove2.me/theorems/fbd94bbf-e86f-5737-95e1-17e0a6a8f9a1
-- title:
--   Cone Mem So
-- statement:
--   Definitions and structural lemmas for Cone Mem So, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConeMemSo.lean

import Mathlib
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_63.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerEigenStatement
import Definitions.hex_20.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBStabilizerThetaStatement
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Filter NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ConeSoB
namespace GlobalTheory.ConeSoB
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ConeSoB


