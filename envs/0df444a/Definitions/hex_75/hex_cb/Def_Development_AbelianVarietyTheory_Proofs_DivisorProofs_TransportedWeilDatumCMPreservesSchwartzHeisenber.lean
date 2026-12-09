-- Prove2me | Definitions.hex_75.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenber
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_TransportedWeilDatumCMPreservesSchwartzHeisenber
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-09T00:11:55.571889+00:00
-- url     : https://prove2.me/theorems/75cb8652-5fdb-521c-abf4-396dc9e11159
-- title:
--   Transported Weil Datum CMPreserves Schwartz Heisenber
-- statement:
--   Definitions and structural lemmas for Transported Weil Datum CMPreserves Schwartz Heisenber, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TransportedWeilDatumCMPreservesSchwartzHeisenber.lean

import Mathlib
import Definitions.hex_24.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransportF
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_d3.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AdelicSchwartzDeterminedBySchrodingerThetaValues
import Definitions.hex_43.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryPairOfTransposedGramInverseGram
import Definitions.hex_a7.hex_88.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformRationalDarbouxQuasiInvariantCmStatement
import Definitions.hex_85.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaTransformHasLevelCmExtensionStatement
import Definitions.hex_87.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousThetaTransformRationalDarbouxCmStatement
import Definitions.hex_25.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffThetaTransformRealLinesCmExtensionStatement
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
noncomputable section
namespace GlobalTheory.TransportHeisF
open Formalism.IndefR.DatumF
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
end GlobalTheory.TransportHeisF
end


