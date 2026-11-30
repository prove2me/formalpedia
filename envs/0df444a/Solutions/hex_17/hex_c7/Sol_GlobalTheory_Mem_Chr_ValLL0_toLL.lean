-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.ValLL0.toLL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T17:11:29.97506+00:00
-- url     : https://prove2.me/submissions/9869e7e4-bb9b-4c21-a550-b0918c44ed83

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne
import Theorems.hex_03.hex_99.Thm_GlobalTheory_Mem_Chr_HChar_ValuesIn_ofLL0

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.Chr
open Formalism.BasicNotions Formalism.FrobeniusOrbits
namespace GlobalTheory.Mem.Chr
namespace ValLL0
theorem _root_.solution {D : D7} {C : CharFrame D} (h : ValLL0 D C) : ValLL D C :=
  ⟨fun j => (h.mu0 j).ofLL0, h.eta.ofLL0, h.chiPsi.ofLL0, h.del.ofLL0, h.del'.ofLL0⟩
end ValLL0
end GlobalTheory.Mem.Chr
