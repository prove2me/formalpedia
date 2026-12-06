-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.isOpen_ballH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:51:39.09358+00:00
-- url     : https://prove2.me/submissions/2d7c0bd3-f57c-4589-bb45-f25c021fda57

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Theorems.hex_de.hex_72.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_coe_ballH
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le
import Theorems.hex_19.hex_09.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isOpen_ballM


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
variable {v : HeightOneSpectrum (𝓞 F)}
variable (v)
namespace PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
theorem _root_.solution (σ : E →ₐ[F] E) (n : ℕ) (R : ℝ) (hR : 0 < R) :
    IsOpen (ballH v σ n R hR.le : Set (HermR (Fv F v) σ n)) := by
  rw [coe_ballH]
  exact IsOpen.preimage (X := HermR (Fv F v) σ n) continuous_subtype_val (isOpen_ballM (v := v) (p := n) (q := n) hR)
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
