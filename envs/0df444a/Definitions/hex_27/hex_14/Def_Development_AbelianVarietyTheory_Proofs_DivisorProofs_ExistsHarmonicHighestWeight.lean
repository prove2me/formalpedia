-- Prove2me | Definitions.hex_27.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeight
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHarmonicHighestWeight
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-04T16:16:14.094028+00:00
-- url     : https://prove2.me/theorems/27147107-782e-586e-88b0-8fd7b03ae904
-- title:
--   Exists Harmonic Highest Weight
-- statement:
--   Definitions and structural lemmas for Exists Harmonic Highest Weight, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsHarmonicHighestWeight.lean

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FischerDecompositionFockNoncompactParts
import Definitions.hex_b9.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockAdjoints
import Definitions.hex_d4.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicsGradedCompactStable
import Definitions.hex_33.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFockHarmonicRepresentativeStatement
import Definitions.hex_cd.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockHarmonicMemFiniteDimensionalCompactStableStatement
import Definitions.hex_bb.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_StableComplementOfKernelExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH GlobalTheory.FockAlg
namespace GlobalTheory.HarmLift
end GlobalTheory.HarmLift


