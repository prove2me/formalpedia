-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert.HeckeRows.split
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T05:33:23.272478+00:00
-- url     : https://prove2.me/submissions/8f43cdd6-6bd0-4e58-b9c3-afd11e582f84

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_89.hex_ec.Def_Development_AbelianVarietyTheory_BlockTheory_ThetaLiftGeometry_HeckeIntertwinersInert
import Theorems.hex_18.hex_ed.Thm_GlobalTheory_IndefiniteRowSideFullHecke_HeckeIntertwinersInert_HeckeRows_rowsAt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField
open Formalism.L2 Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Links Polynomial
open scoped TensorProduct
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
namespace HeckeRows
theorem _root_.solution {R : RealDat D A Ks} (h : HeckeRows R) : HeckeRowsSplit R := h.rowsAt _
end HeckeRows
end GlobalTheory.IndefiniteRowSideFullHecke.HeckeIntertwinersInert
