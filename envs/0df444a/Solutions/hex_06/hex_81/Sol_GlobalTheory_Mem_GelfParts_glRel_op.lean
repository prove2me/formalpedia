-- Prove2me | solution 1 for GlobalTheory.Mem.GelfParts.glRel_op
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:44:19.10097+00:00
-- url     : https://prove2.me/submissions/3f313770-7f82-488a-9436-ac8ebfb99947

import Mathlib
import Definitions.hex_44.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ContinuousOneP
import Definitions.hex_76.hex_14.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegrationByPartsRightDerivativeAdelicQuotientStatement
import Definitions.hex_96.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GelfandOperatorAdjointDecaying
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta GlobalTheory.Mem.Th MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum GlobalTheory.Mem.AutSpace GlobalTheory.IndefiniteRowSideFullHecke.LieAlgebraExponentialFamilies GlobalTheory.CuspDecay GlobalTheory.Mem.Lift
open scoped TensorProduct ContDiff Topology
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.GelfParts
open GlobalTheory.SmoothForms MulOpposite
variable {A : Type} [Ring A] [Algebra ℂ A] {n : ℕ}
attribute [local instance 100] LieRing.ofAssociativeRing
theorem solution {E : Fin n → Fin n → A} (hE : Formalism.REAL.GlRel E) : Formalism.REAL.GlRel fun a b => op (-E a b) := by
  intro a b c d
  apply MulOpposite.unop_injective
  have key : E c d * E a b - E a b * E c d =
      -((if b = c then E a d else 0) - (if d = a then E c b else 0)) := by
    rw [← hE a b c d, neg_sub]
  simp only [MulOpposite.unop_sub, MulOpposite.unop_mul, MulOpposite.unop_op, neg_mul_neg, key]
  split_ifs <;> (simp; try abel)
