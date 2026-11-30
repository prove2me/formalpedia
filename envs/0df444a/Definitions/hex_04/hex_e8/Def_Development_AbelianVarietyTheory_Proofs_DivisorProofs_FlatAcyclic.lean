-- Prove2me | Definitions.hex_04.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAcyclic
-- name    : Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatAcyclic
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-27T11:47:51.72579+00:00
-- url     : https://prove2.me/theorems/04e8beaa-1f71-5143-8a62-8d3ce8a2f2a1
-- title:
--   Flat Acyclic
-- statement:
--   Definitions and structural lemmas for Flat Acyclic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FlatAcyclic.lean

import Mathlib
import Definitions.hex_9c.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarEqZeroOfHolomorphic
import Definitions.hex_5d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAdjointFibreOperatorStatement
import Definitions.hex_ec.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatChernLogHessianStatement
import Definitions.hex_f3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HarmonicSectionLaplacianStatement
import Definitions.hex_25.hex_53.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarSectionPeriodicityStatement
import Definitions.hex_7d.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelImagInverseIdentityStatement
import Definitions.hex_1d.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PeriodicMetricSectionBoundStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe GlobalTheory.TorsionForm
open scoped Real ContDiff
namespace GlobalTheory.TorsionForm.FlatAcyc
end GlobalTheory.TorsionForm.FlatAcyc


