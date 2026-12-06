-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.nM_transpose
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:54:39.542822+00:00
-- url     : https://prove2.me/submissions/ae2c0ffe-46da-48b3-bd10-ca2317c5cddd

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_2d.hex_82.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nA_le_nM
import Theorems.hex_8d.hex_59.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_le_iff
import Theorems.hex_78.hex_76.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_nM_nonneg


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.SwLocFin
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory GlobalTheory.Cont PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter Topology
open scoped TensorProduct Matrix
open PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
set_option linter.unusedSectionVars false
set_option linter.unnecessarySeqFocus false
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable {v : HeightOneSpectrum (𝓞 F)} {σ : E →ₐ[F] E}
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
theorem _root_.solution {p q : ℕ} (x : Matrix (Fin p) (Fin q) (Fv F v ⊗[F] E)) : nM v xᵀ = nM v x := by
  apply le_antisymm
  · exact (nM_le_iff (nM_nonneg x)).2 fun i j => nA_le_nM x j i
  · exact (nM_le_iff (nM_nonneg (v := v) xᵀ)).2 fun i j => nA_le_nM (v := v) xᵀ j i
end PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
