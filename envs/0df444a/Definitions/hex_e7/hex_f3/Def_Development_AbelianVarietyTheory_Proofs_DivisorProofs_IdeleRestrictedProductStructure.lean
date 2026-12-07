-- Prove2me | Definitions.hex_e7.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleRestrictedProductStructure
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleRestrictedProductStructure
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T17:27:46.21534+00:00
-- url     : https://prove2.me/theorems/e7f32620-f2f0-580d-bcc2-69de261f417b
-- title:
--   Idele Restricted Product Structure
-- statement:
--   Definitions and structural lemmas for Idele Restricted Product Structure, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleRestrictedProductStructure.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_ff.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConeIntZero
import Definitions.hex_ec.hex_15.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdemSmulUnitary
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
import Definitions.hex_62.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousUnitAtUnitArch
import Definitions.hex_7f.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdelesCompactOfLocalBounds
import Definitions.hex_0b.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyCompFinMemIntLocAdele
import Definitions.hex_54.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitIdelesOpen
import Definitions.hex_d4.hex_6f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitAtUnitArchOfMemIdelesAt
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.ConeEuler GlobalTheory.ConeSoB GlobalTheory.UnrEuler
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IdeleRestr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
example (x : (AE F E)ˣ) (v : Pl F) : (GlobalTheory.Doubling.unitFin F E v x : Fv F v ⊗[F] E) = compFin F E v x := rfl
end GlobalTheory.IdeleRestr
namespace GlobalTheory.IdeleRestr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.IdeleRestr
namespace GlobalTheory.IdeleRestr
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.IdeleRestr


