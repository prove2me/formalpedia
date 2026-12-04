-- Prove2me | Definitions.hex_cb.hex_77.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NegHarishChandraParamRevEqWeylWeightTop
-- name    : Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NegHarishChandraParamRevEqWeylWeightTop
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T23:23:49.270667+00:00
-- url     : https://prove2.me/theorems/cb77af02-231f-537b-9d6c-391f6f77098c
-- title:
--   Neg Harish Chandra Param Rev Eq Weyl Weight Top
-- statement:
--   Definitions and structural lemmas for Neg Harish Chandra Param Rev Eq Weyl Weight Top, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/NegHarishChandraParamRevEqWeylWeightTop.lean

import Mathlib
import Definitions.hex_cb.hex_7d.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_TopFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.L2.Forms
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
namespace GlobalTheory.Core.Rk.TopParam
def Dset (R : Ranks) (h : HCParam R) : Finset ℚ :=
  (Finset.univ.image h.v ∪ Finset.univ.image (fun j => -h.b j)) ∪
    Finset.univ.biUnion (fun j => TPar.block (-h.e j) R.t)
end GlobalTheory.Core.Rk.TopParam
namespace GlobalTheory.Core.Rk.TopParam
end GlobalTheory.Core.Rk.TopParam


