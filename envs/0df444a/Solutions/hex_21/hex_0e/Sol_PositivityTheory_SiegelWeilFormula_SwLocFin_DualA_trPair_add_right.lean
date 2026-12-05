-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.trPair_add_right
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:16:19.554188+00:00
-- url     : https://prove2.me/submissions/52b3e65a-e1a2-4ba2-b10b-a283f91c2f47

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc Filter Topology
open scoped TensorProduct Matrix
set_option linter.unusedSectionVars false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (R : Type) [CommRing R] [Algebra F R] {n : ℕ}
theorem solution (S T T' : Matrix (Fin n) (Fin n) (R ⊗[F] E)) :
    trPair R S (T + T') = trPair R S T + trPair R S T' := by
  unfold trPair
  simp only [Matrix.add_apply, mul_add, Finset.sum_add_distrib, map_add]
