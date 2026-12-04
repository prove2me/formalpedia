-- Prove2me | solution 1 for Formalism.IndefR.Rat.ratZOfTests
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T10:10:59.419594+00:00
-- url     : https://prove2.me/submissions/a655ac50-8f9a-45cb-ae49-a9f7503a7037

import Mathlib
import Definitions.hex_5c.hex_e1.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RatZOfTests
import Definitions.hex_55.hex_5d.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_CoordRat
import Definitions.hex_75.hex_d0.Def_Formalism_LocalToGlobal_IndefiniteReal_RationalAdjoints_RangeAdjointRat
import Theorems.hex_bb.hex_4f.Thm_Formalism_IndefR_Rat_range_adjoint_rat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField
open scoped InnerProductSpace
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Rat
open Formalism.DivisionValues Formalism.L2.Indef Formalism.L2.DIV Formalism.IndefR.Cx Formalism.IndefR.Cx.CxData
namespace Formalism.IndefR.Rat
theorem _root_.solution : RatZOfTests := by
  intro K _ _ _ Bs A X cv hKR hKL hJR hJL hRT hLT
  refine ⟨fun t => ?_, fun j t => ?_⟩
  · obtain ⟨N, ψ, hψ, hr⟩ := hRT
    exact range_adjoint_rat Bs.v0.embedding (X.jR t) (cv.hR t) (bR t) (hKR t).1 (hKR t).2 (hJR t) (X.Θ t) ψ hψ
      (fun i x => hr t i x)
  · obtain ⟨N, ψ, hψ, hr⟩ := hLT j
    exact range_adjoint_rat Bs.v0.embedding (X.jL j t) (cv.hL j t) (bL j t) (hKL j t).1 (hKL j t).2 (hJL j t)
      (X.θ' j t) ψ hψ (fun i x => hr t i x)
end Formalism.IndefR.Rat
