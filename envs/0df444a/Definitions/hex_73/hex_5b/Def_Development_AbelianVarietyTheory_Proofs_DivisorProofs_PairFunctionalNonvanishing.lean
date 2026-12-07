-- Prove2me | Definitions.hex_73.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFunctionalNonvanishing
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairFunctionalNonvanishing
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-06T20:34:04.388113+00:00
-- url     : https://prove2.me/theorems/735b8c00-bc48-5b0b-a1a9-580b389e1f06
-- title:
--   Pair Functional Nonvanishing
-- statement:
--   Definitions and structural lemmas for Pair Functional Nonvanishing, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PairFunctionalNonvanishing.lean

import Mathlib
import Definitions.hex_cf.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MajINonneg
import Definitions.hex_17.hex_9d.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IsSmoothModerateOfIsAutFunSm_10e9c0855567bdca
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_ef.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SecondConfigurationTripleCompatible
import Definitions.hex_4d.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFactorPureTensorComponentAtPlace
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_18.hex_91.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RankDeficientSchwartzAverageStatement
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PairLinearBarVectorStatement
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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThKSoDecay GlobalTheory.ThKTorus
noncomputable section
namespace GlobalTheory.ThKSoKill
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
end GlobalTheory.ThKSoKill
namespace GlobalTheory.ThKSoKill
end GlobalTheory.ThKSoKill


