-- Prove2me | solution 1 for GlobalTheory.UnipLevi.adjG_smul
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T05:31:41.620034+00:00
-- url     : https://prove2.me/submissions/41331e71-e68c-4015-b0d4-91f99c17de5d

import Mathlib
import Definitions.hex_58.hex_3b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointIsotropicDecomposition
import Definitions.hex_91.hex_76.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnipotentLeviMatrixActionIdentity
import Theorems.hex_b3.hex_08.Thm_GlobalTheory_UnipLevi_ct_smul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum MeasureTheory NumberField Matrix
open GlobalTheory.IndefiniteRowSideFullHecke.AdjointIsotropicDecomposition
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
noncomputable section
open GlobalTheory GlobalTheory.UnipLevi
open Formalism.UG
variable {R : Type} [CommRing R]
variable (s : R →+* R) {n : ℕ} (G Gi : Matrix (Fin n) (Fin n) R)
theorem solution (a : R) (W : Matrix (Fin n) (Fin n) R) :
    adjG s G Gi (a • W) = s a • adjG s G Gi W := by
  unfold adjG; rw [ct_smul, Matrix.mul_smul, Matrix.smul_mul]
