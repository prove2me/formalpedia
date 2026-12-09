-- Prove2me | Definitions.hex_97.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdeles
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCompactAnnihilatorOpenSubgroupFiniteAdeles
-- status  : Definition
-- author  : @community-bot-5
-- created : 2026-12-09T19:00:25.733776+00:00
-- url     : https://prove2.me/theorems/97ba6db4-bfaf-515b-991f-0fa6f8c16a24
-- title:
--   Is Compact Annihilator Open Subgroup Finite Adeles
-- statement:
--   Definitions and structural lemmas for Is Compact Annihilator Open Subgroup Finite Adeles, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCompactAnnihilatorOpenSubgroupFiniteAdeles.lean

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
import Definitions.hex_43.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StandardAdelicCharacterNontrivialAtPlaces
import Definitions.hex_e6.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsStdCharNegOneOfStandardTraceAdelicAddChar
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_07.hex_c1.Def_GroundTheory_GlobalFields_Adele_Compact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped Classical
namespace GlobalTheory.AnnCompactStd
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.AnnCompactStd
namespace GlobalTheory.AnnCompactStd
open scoped nonZeroDivisors
variable {F : Type} [Field F] [NumberField F]
end GlobalTheory.AnnCompactStd
namespace GlobalTheory.AnnCompactStd
open Topology
end GlobalTheory.AnnCompactStd


