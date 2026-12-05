-- Prove2me | solution 1 for GlobalTheory.TypeAsm.CovTrans.trI_mul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T10:15:04.347433+00:00
-- url     : https://prove2.me/submissions/9233460b-e1b5-46d3-8472-9f79ae7efb24

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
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
theorem solution (a b : X.B.I.Ginf) : trI C (a * b) = GlobalTheory.DegVol.mulP (trI C a) (trI C b) := by
  funext τ
  apply Matrix.of.injective
  show Matrix.of (trI C (a * b) τ) = Matrix.of (trI C a τ) * Matrix.of (trI C b τ)
  rw [trI_of, trI_of, trI_of]
  rw [show Formalism.MainNotions.S.uMat ((a * b) (vOf X τ)) = Formalism.MainNotions.S.uMat (a (vOf X τ)) * Formalism.MainNotions.S.uMat (b (vOf X τ)) from rfl]
  generalize Formalism.MainNotions.S.uMat (a (vOf X τ)) = A
  generalize Formalism.MainNotions.S.uMat (b (vOf X τ)) = B
  have h := (C.isT τ).2.1
  calc C.Qi τ * (A * B) * C.Q τ = C.Qi τ * A * (C.Q τ * C.Qi τ) * B * C.Q τ := by
        rw [h]; simp only [Matrix.mul_one, Matrix.mul_assoc]
    _ = C.Qi τ * A * C.Q τ * (C.Qi τ * B * C.Q τ) := by simp only [Matrix.mul_assoc]
