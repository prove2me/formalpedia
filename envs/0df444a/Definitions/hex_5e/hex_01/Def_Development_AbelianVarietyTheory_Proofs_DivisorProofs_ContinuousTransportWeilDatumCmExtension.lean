-- Prove2me | Definitions.hex_5e.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportWeilDatumCmExtension
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousTransportWeilDatumCmExtension
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-10T22:00:45.575582+00:00
-- url     : https://prove2.me/theorems/5e01beb8-988b-5d76-9205-f9bc15c78016
-- title:
--   Continuous Transport Weil Datum Cm Extension
-- statement:
--   Definitions and structural lemmas for Continuous Transport Weil Datum Cm Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ContinuousTransportWeilDatumCmExtension.lean

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_ac.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsContOnOfLocal
import Definitions.hex_88.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzContinuousAtOfPointwiseOfBounded
import Definitions.hex_fc.hex_42.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenberStatement
import Definitions.hex_18.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLocalFiniteDimensionalFinitePartsWeilTransStatement
import Definitions.hex_85.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousWeilDatumTransportCmApplyStatement
import Definitions.hex_f9.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilDatumTransportArchimedeanSliceSchwartzBoundsStatement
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
namespace GlobalTheory.WeilContF
end GlobalTheory.WeilContF


