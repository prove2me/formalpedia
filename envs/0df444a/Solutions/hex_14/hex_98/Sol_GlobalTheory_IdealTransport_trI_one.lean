-- Prove2me | solution 1 for GlobalTheory.IdealTransport.trI_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T21:44:28.311446+00:00
-- url     : https://prove2.me/submissions/b7301559-4984-44e8-8bda-3e33b9860ff3

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_5c.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SpanImageLeOf
import Theorems.hex_51.hex_f5.Thm_GlobalTheory_IdealTransport_trI_singleton

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
noncomputable section
open GlobalTheory GlobalTheory.IdealTransport
variable {E E' : Type} [Field E] [NumberField E] [Field E'] [NumberField E'] (e : E ≃+* E')
namespace GlobalTheory.IdealTransport
theorem _root_.solution : trI e 1 = 1 := by
  conv_lhs => rw [Submodule.one_eq_span]
  rw [trI_singleton, map_one, ← Submodule.one_eq_span]
end GlobalTheory.IdealTransport
