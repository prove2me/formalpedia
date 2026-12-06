-- Prove2me | solution 2 for PositivityTheory.SiegelWeilFormula.SwLocFin.Shell.setIntegral_comp_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T01:56:16.125688+00:00
-- url     : https://prove2.me/submissions/fd5b79ae-eb50-43c2-9c84-e0129e910ae5

import Definitions.hex_51.hex_ce.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_MeasurePreservingOfAddEquiv
import Definitions.hex_db.hex_51.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellInv
import Definitions.hex_a7.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_ShellNu
import Definitions.hex_b4.hex_28.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_LocalCharacterIntegrals_SetIntegralCharEqZero
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he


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
theorem _root_.solution {G : Type*} [MeasurableSpace G] (μ : Measure G) (e : G ≃ᵐ G)
    (he : MeasurePreserving e μ μ) (S : Set G) (hSm : MeasurableSet S) (hS : e ⁻¹' S = S) (f : G → ℂ) :
    ∫ b in S, f (e b) ∂μ = ∫ b in S, f b ∂μ := by
  rw [← integral_indicator hSm, ← integral_indicator hSm]
  have hmem : ∀ b, e b ∈ S ↔ b ∈ S := fun b => by
    rw [← Set.mem_preimage, hS]
  have : S.indicator (fun b => f (e b)) = (S.indicator f) ∘ e := by
    funext b
    by_cases hb : b ∈ S
    · rw [Set.indicator_of_mem hb, Function.comp_apply, Set.indicator_of_mem ((hmem b).2 hb)]
    · rw [Set.indicator_of_notMem hb, Function.comp_apply, Set.indicator_of_notMem (fun h => hb ((hmem b).1 h))]
  rw [this]
  exact he.integral_comp' (S.indicator f)
end PositivityTheory.SiegelWeilFormula.SwLocFin.Shell
