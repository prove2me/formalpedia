-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.DualA.isCompact_ballH
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T03:12:11.489152+00:00
-- url     : https://prove2.me/submissions/c3c9fd48-2a7d-4e16-83aa-a96cc1c4388b

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_a9.hex_c8.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_AnnihilatorDuality
import Theorems.hex_0f.hex_a7.Thm_P2M_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_isClosed_HermR__e18b5bba7d00
import Theorems.hex_de.hex_72.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_DualA_coe_ballH
import Theorems.hex_39.hex_7f.Thm_PositivityTheory_SiegelWeilFormula_SwLocFin_isCompact_ballM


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
theorem _root_.solution (σ : E →ₐ[F] E) (n : ℕ) (R : ℝ) (hR : 0 ≤ R) :
    IsCompact (ballH v σ n R hR : Set (HermR (Fv F v) σ n)) := by
  rw [coe_ballH]
  exact (isClosed_HermR' σ n).isClosedEmbedding_subtypeVal.isCompact_preimage
    (isCompact_ballM R)
end PositivityTheory.SiegelWeilFormula.SwLocFin.DualA
