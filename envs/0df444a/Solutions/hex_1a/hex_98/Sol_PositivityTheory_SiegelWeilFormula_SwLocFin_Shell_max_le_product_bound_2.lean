-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.max_le_product_bound
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T01:49:52.851019+00:00
-- url     : https://prove2.me/submissions/64342f2e-c8fa-4cab-b57e-41ff7431dc2e

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_cb.hex_c2.Thm_GlobalTheory_SmGL_IsSubquotient_trans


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
theorem _root_.solution {Cm Cs a β t1 t2 t3 : ℝ} (hCm : 0 ≤ Cm) (hCs : 0 ≤ Cs) (ha : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 ≤ β) (h1 : t1 ≤ Cm * (Cs * a) * β) (h2 : t2 ≤ Cm * β * a) (h3 : t3 ≤ Cm * t1 * a) :
    max (max t1 t2) t3 ≤ (Cm * Cs + Cm + Cm * Cm * Cs) * a * β := by
  have h3' : t3 ≤ Cm * (Cm * (Cs * a) * β) * a := h3.trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h1 hCm) ha)
  have e1 : 0 ≤ Cm * Cs * a * β := by positivity
  have e2 : 0 ≤ Cm * a * β := by positivity
  have e3 : Cm * Cm * Cs * a * β * a ≤ Cm * Cm * Cs * a * β := by
    have : 0 ≤ Cm * Cm * Cs * a * β := by positivity
    nlinarith
  refine max_le (max_le ?_ ?_) ?_ <;> nlinarith
end PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
