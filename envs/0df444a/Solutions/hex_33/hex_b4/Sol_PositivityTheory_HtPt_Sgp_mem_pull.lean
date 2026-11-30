-- Prove2me | solution 1 for PositivityTheory.HtPt.Sgp.mem_pull
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T17:49:03.633033+00:00
-- url     : https://prove2.me/submissions/9b8e581f-0fff-48a0-989e-0faf388b61f1

import Mathlib
import Definitions.hex_fb.hex_e5.Def_Development_WeilBound_CoreStatements_TorusUniformisation_ChowMahlerFamilies_ValLeOfMem
import Definitions.hex_1d.hex_cc.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsDualOf
import Definitions.hex_1e.hex_6e.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_CompMemAddFun
import Definitions.hex_32.hex_38.Def_ReciprocityTheory_DualLattices_HasLenLeOfSurj
import Definitions.hex_ac.hex_90.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ValCastSub

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.GR GlobalTheory.CompanionTheory.Ar.Num.FamEx
open PositivityTheory.Xgn.TestGroupPoint
open scoped Matrix
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Sgp
variable {R : Type} [CommRing R]
variable {C : Type} [Field C] [Algebra R C] {v : Valuation C NNReal}
variable {E : Type} [Field E] [NumberField E] {n : ℕ}
namespace PositivityTheory.HtPt.Sgp
theorem _root_.solution {X Y : Type} [AddCommGroup X] [Fintype X] [DecidableEq X] [AddCommGroup Y] [Fintype Y]
    [DecidableEq Y] (φ : X ≃+ Y) (AA : HopfOrder (C := C) R Y) (g : X → C) :
    g ∈ (hopfPull φ AA).carrier ↔ ∃ f ∈ AA.carrier, (fun x => f (φ x)) = g := Submodule.mem_map
end PositivityTheory.HtPt.Sgp
