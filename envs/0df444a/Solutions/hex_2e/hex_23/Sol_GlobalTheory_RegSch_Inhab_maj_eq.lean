-- Prove2me | solution 1 for GlobalTheory.RegSch.Inhab.maj_eq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:13:20.090459+00:00
-- url     : https://prove2.me/submissions/d3697beb-4819-41af-8492-fdd632be1658

import Mathlib
import Definitions.hex_be.hex_c3.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_SphericalEisensteinSeriesOnGroup
import Definitions.hex_91.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_ContinuesConst
import Definitions.hex_8f.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IsSelfDualAtSumLattice
import Theorems.hex_36.hex_c8.Thm_GlobalTheory_RegSch_Inhab_compInf_cA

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
theorem solution (V : HSp D) (a : GL (Fin V.rank) (AE D)) (w : InfinitePlace D.host.F) :
    Formalism.UG.cT (sigR w.Completion D.sp.cm.sig) (Formalism.UG.bc (compInf D.host.F D.host.E w) a).1 * JR w.Completion V.gram *
      (Formalism.UG.bc (compInf D.host.F D.host.E w) a).1 = (adj a.1 * gA V * a.1).map (compInf D.host.F D.host.E w) := by
  rw [Matrix.map_mul, Matrix.map_mul]
  congr 2
  ext i j
  exact (compInf_cA w _).symm
