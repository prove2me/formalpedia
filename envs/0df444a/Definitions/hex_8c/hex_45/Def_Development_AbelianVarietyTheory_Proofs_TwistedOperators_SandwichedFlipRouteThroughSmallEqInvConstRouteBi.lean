-- Prove2me | Definitions.hex_8c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SandwichedFlipRouteThroughSmallEqInvConstRouteBi
-- name    : Development_AbelianVarietyTheory_Proofs_TwistedOperators_SandwichedFlipRouteThroughSmallEqInvConstRouteBi
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-05T22:46:20.740844+00:00
-- url     : https://prove2.me/theorems/8c45e100-d475-5341-b80d-07c22e4172da
-- title:
--   Sandwiched Flip Route Through Small Eq Inv Const Route Bi
-- statement:
--   Definitions and structural lemmas for Sandwiched Flip Route Through Small Eq Inv Const Route Bi, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/SandwichedFlipRouteThroughSmallEqInvConstRouteBi.lean

import Mathlib
import Definitions.hex_c9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathArgsOfNotMem
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.L2.DIV
open IsDedekindDomain NumberField MeasureTheory GlobalTheory.ChiGrid GlobalTheory.FunObj GlobalTheory.RowTest GlobalTheory.StdFrames GlobalTheory.RowClaim GlobalTheory.FlipRun
attribute [local instance] Formalism.BasicNotions.Host.cmStar GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField borelKw borelSpaceKw
open scoped Pointwise
noncomputable section
namespace GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
section Lin
variable (W : G.Weil) (M : Vol G)
end Lin
end GlobalTheory.FlipRun
namespace GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
open scoped TensorProduct
end GlobalTheory.FlipRun


