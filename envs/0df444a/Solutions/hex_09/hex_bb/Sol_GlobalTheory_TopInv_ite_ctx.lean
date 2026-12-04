-- Prove2me | solution 1 for GlobalTheory.TopInv.ite_ctx
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T11:31:04.371572+00:00
-- url     : https://prove2.me/submissions/95aa4e8e-96f1-4d51-ab4f-ade95b7b41a1

import Mathlib
import Definitions.hex_69.hex_33.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_WeightedChainData
import Definitions.hex_75.hex_6c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DatumPeriodicMulLatticeFinal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions
noncomputable section
open GlobalTheory GlobalTheory.TopInv
open Formalism.L2.Col.LocE Formalism.L2.Col.Loc
namespace GlobalTheory.TopInv
theorem _root_.solution {α : Type} {b c : Prop} {db : Decidable b} {dc : Decidable c} {x y u : α} (h : b ↔ c) (ht : c → x = u) :
    @ite _ b db x y = @ite _ c dc u y := by
  by_cases hc : c
  · rw [if_pos hc, if_pos (h.2 hc), ht hc]
  · rw [if_neg hc, if_neg fun hb => hc (h.1 hb)]
end GlobalTheory.TopInv
