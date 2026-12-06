-- Prove2me | Definitions.hex_ab.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemRangeMapSubtypeOfContr
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_MemRangeMapSubtypeOfContr
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-12-05T18:50:06.321262+00:00
-- url     : https://prove2.me/theorems/ab8e011b-486f-5e1e-8fdb-22c9aba958bd
-- title:
--   Mem Range Map Subtype Of Contr
-- statement:
--   Definitions and structural lemmas for Mem Range Map Subtype Of Contr, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/MemRangeMapSubtypeOfContr.lean

import Mathlib
import Definitions.hex_75.hex_aa.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_FiniteSupport
import Definitions.hex_ac.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ProdUpdateSelf
import Theorems.hex_1f.hex_7d.Thm_GlobalTheory_IndefiniteRowSideFullHecke_KTypeExtension_rep_mem_kFin

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum
open Matrix MeasureTheory GlobalTheory.Chain GlobalTheory.Chain.RealIt
open GlobalTheory.IndefiniteRowSideFullHecke.KTypeExtension (kFin KVec KMap maxCpt rep_mem_kFin)
open scoped TensorProduct InnerProductSpace Classical
open GlobalTheory.Chain.IoLift
attribute [local instance] Formalism.BasicNotions.Host.cmStar
namespace GlobalTheory.Chain.IoLift
end GlobalTheory.Chain.IoLift


