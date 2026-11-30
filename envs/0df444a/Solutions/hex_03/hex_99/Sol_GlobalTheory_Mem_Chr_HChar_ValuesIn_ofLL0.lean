-- Prove2me | solution 1 for GlobalTheory.Mem.Chr.HChar.ValuesIn.ofLL0
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:02:19.709314+00:00
-- url     : https://prove2.me/submissions/335f1835-d6aa-497a-87f6-317bf7d207f7

import Mathlib
import Definitions.hex_5f.hex_77.Def_Formalism_LocalRingCardinality_DataTheta
import Definitions.hex_6f.hex_1a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsUnitaryOfOrder
import Definitions.hex_36.hex_8f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_TrueColumnChoicesHeckeCharReferenceEqOne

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
namespace HChar.ValuesIn
theorem _root_.solution {D : D7} {χ : HChar D.host.E} {s : ℝ} (h : χ.ValuesIn s (embLL0 D)) :
    χ.ValuesIn s D.what₂.embLL := fun v hv => by
  obtain ⟨y, hy⟩ := h v hv
  exact ⟨(y : D.what₂.LL), hy⟩
end HChar.ValuesIn
end GlobalTheory.Mem.Chr
