-- Prove2me | solution 1 for GlobalTheory.TypeAsm.CovTrans.measurableSet_Sg
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T19:28:11.180167+00:00
-- url     : https://prove2.me/submissions/b2ab24d5-5777-48ad-98c1-a38ac7c67be9

import Mathlib
import Definitions.hex_e7.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_RowsMeanC
import Definitions.hex_59.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_ConcreteLevelAdelicSubset
import Definitions.hex_0c.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_StrictFundamentalSetUnipotentOnBesselModels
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
theorem solution : MeasurableSet (Sg C) := by
  have : Sg C = ⋂ τ, (fun x : D.what₂.Tau → Formalism.QuantumDeterminants.Mt D.R.k D.R.rS => x τ) ⁻¹'
      {y : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS | Formalism.REAL.inUJ (X.B.I.ε (vOf X τ)) (C.Q τ * Matrix.of y * C.Qi τ)} := by
    ext x; simp [Sg]
  rw [this]
  refine MeasurableSet.iInter (fun τ => measurable_pi_apply τ ?_)
  apply IsClosed.measurableSet
  unfold Formalism.REAL.inUJ
  have hm : Continuous (fun y : Formalism.QuantumDeterminants.Mt D.R.k D.R.rS => C.Q τ * Matrix.of y * C.Qi τ) :=
    (continuous_const.matrix_mul continuous_id).matrix_mul continuous_const
  exact isClosed_eq ((hm.matrix_conjTranspose.matrix_mul continuous_const).matrix_mul hm) continuous_const
