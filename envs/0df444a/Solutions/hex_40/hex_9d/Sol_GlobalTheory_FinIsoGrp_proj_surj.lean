-- Prove2me | solution 1 for GlobalTheory.FinIsoGrp.proj_surj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T04:11:11.559414+00:00
-- url     : https://prove2.me/submissions/95a6df46-9396-4b88-a5a0-7a1b9eb66603

import Mathlib
import Definitions.hex_9e.hex_f2.Def_Formalism_LocalToGlobal_IndefiniteReal_ConcretePkgSpec
import Definitions.hex_33.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_CutTuples2
import Definitions.hex_cc.hex_61.Def_Formalism_LocalToGlobal_Divisibility_LiftLatLemmas
import Definitions.hex_d5.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinRepApply
import Definitions.hex_6c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdelicUnitaryGroupIso
import Theorems.hex_79.hex_ff.Thm_GlobalTheory_FinIsoGrp_prod_surj
import Theorems.hex_e1.hex_e5.Thm_GlobalTheory_FinIsoGrp_swap_bij

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory IsDedekindDomain NumberField
open Formalism.L2.Theta Formalism.L2.DIV Formalism.L2.Indef Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Lev Formalism.IndefR.Mult Formalism.IndefR.Cx Polynomial
open scoped TensorProduct InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.CuspMult
open GlobalTheory GlobalTheory.FinIsoGrp
namespace GlobalTheory.FinIsoGrp
theorem _root_.solution (D : D7) (y : Formalism.IndefR.Lev.EAf D) : ∃ x, pInf D x = 0 ∧ qFin D x = y := by
  obtain ⟨y', rfl⟩ := (swap_bij D).2 y
  obtain ⟨x, hx1, hx2⟩ := prod_surj (F := D.host.F) (A := Ainf D.host.F) y'
  exact ⟨x, hx1, congrArg (swapAE D) hx2⟩
end GlobalTheory.FinIsoGrp
