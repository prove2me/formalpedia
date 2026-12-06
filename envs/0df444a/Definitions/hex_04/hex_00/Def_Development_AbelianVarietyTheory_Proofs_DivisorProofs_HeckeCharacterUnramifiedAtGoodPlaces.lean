-- Prove2me | Definitions.hex_04.hex_00.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedAtGoodPlaces
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeckeCharacterUnramifiedAtGoodPlaces
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-06T00:48:22.291605+00:00
-- url     : https://prove2.me/theorems/04000600-a1e6-5e57-8679-90bfbbfd4271
-- title:
--   Hecke Character Unramified At Good Places
-- statement:
--   Definitions and structural lemmas for Hecke Character Unramified At Good Places, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeckeCharacterUnramifiedAtGoodPlaces.lean

import Mathlib
import Definitions.hex_96.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LogAbsEEqZero
import Definitions.hex_68.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousLogHomIsMultipleOfLogAbs
import Definitions.hex_c7.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PlacesAboveAndNontrivialAbs
import Definitions.hex_84.hex_84.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIsSplitChartOne
import Definitions.hex_c1.hex_35.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RamificationIdxEqOneOfIsSquare
import Definitions.hex_20.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FullySplitPrimesDensityOneStatement
import Definitions.hex_6a.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TrivialOfDensityOneStatement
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
namespace GlobalTheory.CtTypGlob
open GlobalTheory.IdeleLogHom GlobalTheory.CtTyp GroundTheory.Global GroundTheory.Global.AdeleBaseChange
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.CtTypGlob


