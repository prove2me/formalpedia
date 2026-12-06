-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.exists_nM_cs
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T02:26:21.174706+00:00
-- url     : https://prove2.me/submissions/34c6c0d3-ad5c-4aee-b8bd-7bf7fab89d29

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_09.hex_d5.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_Shell_nM_transpose
import Theorems.hex_3e.hex_10.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_ShNu_nM_transpose
import Theorems.hex_ed.hex_cf.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_exists_nM_sig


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
variable (v)
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
theorem _root_.solution (σ : E →ₐ[F] E) (p q : ℕ) : ∃ C, 0 ≤ C ∧ ∀ x : Matrix (Fin p) (Fin q) (Fv F v ⊗[F] E),
    nM v (cs σ x) ≤ C * nM v x := by
  obtain ⟨C, hC, h⟩ := exists_nM_sig v σ p q
  exact ⟨C, hC, fun x => by rw [cs, nM_transpose]; exact h x⟩
end PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
