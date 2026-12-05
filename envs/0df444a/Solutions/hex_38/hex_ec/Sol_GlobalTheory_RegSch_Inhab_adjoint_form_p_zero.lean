-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.adjoint_form_p_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T04:44:05.846693+00:00
-- url     : https://prove2.me/submissions/5391475b-b968-4c02-a472-feb44cc8f889

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_b8.hex_de.Thm_GlobalTheory_MixModel_adj_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix Classical TensorProduct
open MeasureTheory NumberField IsDedekindDomain Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.Eis GlobalTheory.MixModel GlobalTheory.RegSW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.RegSch GlobalTheory.RegSch.Inhab
variable {D : D7}
variable {T T' : HSp D} {t : ℕ} (d : HypDec T T' t)
variable (c : Mx D T'.rank T'.rank)
theorem solution : adj d.p0 ⬝ ((adj c ⬝ c) ⬝ d.p0) = adj (c ⬝ d.p0) ⬝ (c ⬝ d.p0) := by
  rw [adj_mul, Matrix.mul_assoc, Matrix.mul_assoc]
