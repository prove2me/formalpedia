-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.LatticesOverBalls.two_mul_half
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T20:22:42.677255+00:00
-- url     : https://prove2.me/submissions/4289d00e-a66a-42b1-9aba-7ba0419f78e1

import Mathlib
import Definitions.hex_f0.hex_74.Def_Formalism_LocalToGlobal_IndefiniteReal_FWExist
import Definitions.hex_3a.hex_91.Def_Formalism_LocalToGlobal_IndefiniteReal_OneMapEq
import Definitions.hex_8d.hex_00.Def_Formalism_LocalToGlobal_ProjectiveLattices_HeckeJ
import Definitions.hex_62.hex_b4.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_HeckeSupportLattices

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.LatticesOverBalls
open Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Arith Formalism.IndefR.Mult
  Formalism.IndefR.FWT Formalism.L2.Pj
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T0 : Type} {A : FamIn D.what₂.LL G Pl0 T0 D.R.m}
namespace GlobalTheory.IndefiniteRowSideFullHecke.LatticesOverBalls
theorem _root_.solution : 2 * (D.R.nV / 2) = D.R.nV := Nat.two_mul_div_two_of_even (kapDom D).2
end GlobalTheory.IndefiniteRowSideFullHecke.LatticesOverBalls
