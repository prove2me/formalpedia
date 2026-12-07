-- Prove2me | Definitions.hex_98.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayIntegrable
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayIntegrable
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T10:04:42.679383+00:00
-- url     : https://prove2.me/theorems/9803b67e-834f-526d-aa08-4b2fd6b0ce49
-- title:
--   Idele Decay Integrable
-- statement:
--   Definitions and structural lemmas for Idele Decay Integrable, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IdeleDecayIntegrable.lean

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_d0.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DecayNonneg
import Definitions.hex_e5.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbsInfEqOne
import Definitions.hex_e6.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecayMeasurableStatement
import Definitions.hex_df.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerIsOpenStatement
import Definitions.hex_40.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerAbsFiniteEqOneStatement
import Definitions.hex_7e.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleDecaySizeArchimedeanUnitInvariantStatement
import Definitions.hex_95.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleCosetRepresentativesSummableStatement
import Definitions.hex_87.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IdeleStabilizerDecayIntegralFiniteStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
noncomputable section
namespace GlobalTheory.IdeleTate
open GlobalTheory.IdeleDecay
attribute [local instance] GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.modTop
local instance borelIdeleT (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    BorelSpace (AE F E)ˣ := ⟨rfl⟩
end GlobalTheory.IdeleTate


