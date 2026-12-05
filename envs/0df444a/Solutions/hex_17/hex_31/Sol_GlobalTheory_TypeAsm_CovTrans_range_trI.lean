-- Prove2me | solution 1 for GlobalTheory.TypeAsm.CovTrans.range_trI
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:52:06.901701+00:00
-- url     : https://prove2.me/submissions/8722553d-6fa6-4545-bcbd-c4d21d062a19

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
import Theorems.hex_f4.hex_a3.Thm_GlobalTheory_TypeAsm_CovTrans_conj_cancel
import Theorems.hex_f0.hex_66.Thm_GlobalTheory_TypeAsm_CovTrans_trI_back
import Theorems.hex_71.hex_2e.Thm_GlobalTheory_TypeAsm_CovTrans_trI_of
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise NNReal
open MeasureTheory Matrix NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full
  Formalism.L2.SG.LocWSOf Formalism.MainNotions.S.Cnt Formalism.L2.SG.KappaOffDiagonal Formalism.MainNotions.LatticeGluingRadicals GlobalTheory.TypeAsm
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.TypeAsm GlobalTheory.TypeAsm.CovTrans
open Formalism.L2.SG.LocWSOf
variable {D : D7} {X : HidaSetting D} (C : Choice X 1)
theorem solution : Set.range (trI C) = Sg C := by
  ext x
  constructor
  · rintro ⟨a, rfl⟩ τ
    rw [trI_of]
    rw [conj_cancel _ _ (C.isT _).2.1]
    exact (a (vOf X τ)).2
  · intro hx
    exact ⟨back C x, trI_back C hx⟩
