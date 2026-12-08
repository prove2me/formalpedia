-- Prove2me | solution 3 for Formalism.L2.Pj.latticeForm_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T10:09:59.684472+00:00
-- url     : https://prove2.me/submissions/45de983d-a1c3-48e0-aa71-9116491dbae3

import Definitions.hex_8f.hex_1b.Def_Formalism_LocalToGlobal_ProjectiveLattices_BetaAddRight
import Definitions.hex_c6.hex_66.Def_Formalism_LocalToGlobal_ProjectiveLattices_LatPAddRight
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Out
open Formalism.MainNotions.DIV.Cons (SCF intO)
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
attribute [instance] LatB.add LatB.free LatB.fin LatB.md
open PointsOfFlagModel
variable {H : Host E} {Dw : Datum H} {l : Level H} {Xo : Moduli Dw l} {c : Coeff l} {p : ℕ}
variable {T : Tower p Xo c}
theorem solution (hN : N3Tower T) (hA : AddTow T) {Z : MdlC} (y : Pt T Z) (a b : YlatP hN y) :
    beP hN hA y a b = (lattice₂ hN y).beta a b := by
  try intros
  first
  | rfl
  | simp
  | simp_all
  | (ext; simp_all)
  | ring
  | omega
  | norm_num
  | decide
  | grind
  | aesop
  | (try unfold beP; try unfold beta; first | rfl | simp_all | ring | omega | grind | aesop)
