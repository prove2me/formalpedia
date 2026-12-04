-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel.rowTest_toCx_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T10:18:12.225616+00:00
-- url     : https://prove2.me/submissions/5afbdf33-b3aa-43c8-9e9b-b0e17dedc59c

import Mathlib
import Definitions.hex_a6.hex_de.Def_Formalism_LocalToGlobal_IndefiniteReal_LinksChar
import Definitions.hex_a3.hex_b8.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_RationalRowTestKernel
import Theorems.hex_70.hex_65.Thm_GlobalTheory_IndefiniteRowSideFullHecke_RationalRowTestKernel_test_tw_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.DivisionValues
open Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.Cx
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 T : Type} {A : FamIn D.what₂.LL G Pl0 T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
namespace GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel
theorem _root_.solution (R : RealDat D A Ks) (F : Face D A) : RowTest (R.toCx F) ↔ RowTestModel R :=
  test_tw_iff (E := R.HE.H) (twAt D.what₂.embLL A.v0) R.emb0 (ι := T) (X := fun t => A.fam.amb.FR t) fun t x => R.Th t (R.jX t x)
end GlobalTheory.IndefiniteRowSideFullHecke.RationalRowTestKernel
