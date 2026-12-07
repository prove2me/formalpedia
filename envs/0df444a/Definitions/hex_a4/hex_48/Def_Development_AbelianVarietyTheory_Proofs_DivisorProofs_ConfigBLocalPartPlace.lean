-- Prove2me | Definitions.hex_a4.hex_48.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartPlace
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigBLocalPartPlace
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T16:37:48.892526+00:00
-- url     : https://prove2.me/theorems/a4489ad1-c5c3-535b-821c-c359155dd056
-- title:
--   Config BLocal Part Place
-- statement:
--   Definitions and structural lemmas for Config BLocal Part Place, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigBLocalPartPlace.lean

import Mathlib
import Definitions.hex_7d.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocPart
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_a9.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UAtMemIsoB
import Definitions.hex_61.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchrodingerLocallyConstantStatement
import Definitions.hex_fc.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientTendstoZeroStatement
import Definitions.hex_f1.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalCoefficientIdeleScalingStatement
import Definitions.hex_0c.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceCharacterAnnihilatorCompactStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.LemF
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.ThK.LemF.ShiftSupp
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
end GlobalTheory.ThK.LemF.ShiftSupp
end


