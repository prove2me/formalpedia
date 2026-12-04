-- Prove2me | Definitions.hex_1d.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerLeFinset
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_KerLeFinset
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T10:10:26.042109+00:00
-- url     : https://prove2.me/theorems/1db92983-2191-52cc-a1f8-1e104b7c6a1a
-- title:
--   Ker Le Finset
-- statement:
--   Definitions and structural lemmas for Ker Le Finset, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/KerLeFinset.lean

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
namespace GlobalTheory.Chain.IoLift.Factor
attribute [local instance] Formalism.BasicNotions.Host.cmStar
end GlobalTheory.Chain.IoLift.Factor
end


