-- Prove2me | solution 1 for GlobalTheory.FlipRun.sand_zip_append
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T12:16:34.939779+00:00
-- url     : https://prove2.me/submissions/0142d95a-c809-4bc1-b625-4aeb697cb4e6

import Mathlib
import Definitions.hex_c9.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PathArgsOfNotMem
import Definitions.hex_8c.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_SandwichedFlipRouteThroughSmallEqInvConstRouteBi
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d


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
open GlobalTheory GlobalTheory.FlipRun
variable {D : D7} {T : Type} {L : LevCh D T} {sc : Consts} {G : GridData L sc}
namespace GlobalTheory.FlipRun
theorem _root_.solution {S S' S'' : Arrow T → Type} (φ : ∀ a, S a → S' a → S'' a) {X Y : Node} {p : Path T X Y}
    (d : p.Fam S) (u : p.Fam S') : ∀ {Z : Node} {q : Path T Y Z} (e : q.Fam S) (v : q.Fam S'),
    Path.Fam.zip φ (d.append e) (u.append v) = (Path.Fam.zip φ d u).append (Path.Fam.zip φ e v)
  | _, .nil, _, _ => rfl
  | _, .snoc a q, e, v => by
    show (Path.Fam.zip φ (d.append e.1) (u.append v.1), φ a e.2 v.2) =
      ((Path.Fam.zip φ d u).append (Path.Fam.zip φ e.1 v.1), φ a e.2 v.2)
    rw [solution φ d u e.1 v.1]
end GlobalTheory.FlipRun
