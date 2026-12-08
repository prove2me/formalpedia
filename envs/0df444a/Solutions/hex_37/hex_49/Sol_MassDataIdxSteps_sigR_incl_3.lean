-- Prove2me | solution 3 for MassDataIdxSteps.sigR_incl
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-08T15:37:06.436562+00:00
-- url     : https://prove2.me/submissions/677d2830-ae14-47c8-8370-afcaa862ec45

import Mathlib
import Definitions.hex_65.hex_52.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_FirstRaisingMemEquivariant
import Definitions.hex_a0.hex_c4.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LatticeIndices_SecondEmbeddingEqStar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MassDataIdxSteps
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.SG.Sub Formalism.L2.SG.TypedSets NumberField IsDedekindDomain Formalism.BasicNotions
  Formalism.L2.SG.HidaSetting
open scoped TensorProduct
variable {D : D7} (X : HidaSetting D) (p : TypX X) (θ : TpX X p ≃ₐ[FpX X p] FpX X p × FpX X p)
theorem solution (e : X.B.I.E) :
    sigR (FpX X p) X.B.I.cm.sig (inclR (FpX X p) e) = inclR (FpX X p) (star e) := by
  try intros
  first
  | rfl
  | ring
  | abel
  | norm_num
  | simp
  | simp_all
  | (simp_all; first | ring | abel | norm_num)
  | (field_simp; first | ring | simp_all)
  | (ext; simp_all)
  | grind
  | aesop
  | (try unfold sigR; try unfold FpX; try unfold X.B.I.cm.sig; first | rfl | ring | abel | norm_num | simp_all | grind)
