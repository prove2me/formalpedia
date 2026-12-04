-- Prove2me | solution 1 for PositivityTheory.SiegelWeilFormula.GReal.exists_ybHomeo
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T17:04:35.95411+00:00
-- url     : https://prove2.me/submissions/bf472082-ffbb-4a85-a16e-41226128f30e

import Definitions.hex_91.hex_52.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhitGenOf
import Definitions.hex_47.hex_ec.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_HolomorphicContinuation_MollifiedIntegrability_Integr
import Definitions.hex_c2.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelWeilUnitaryConvergentOfSiegelWeilConvergen
import Definitions.hex_cb.hex_0a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_RealGaussianTraces_SecondCountableTens
import Theorems.hex_36.hex_fb.Thm_PositivityTheory_SiegelWeilFormula_GReal_exists_hermHomeo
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
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GReal
open HeckeCharacterZeroLocus.SiegelWeilU NumberField MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.Rg.Sw PositivityTheory.SiegelWeilFormula.Gen
open scoped TensorProduct Matrix NNReal
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
namespace PositivityTheory.SiegelWeilFormula.GReal
theorem _root_.solution (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (ψ : AddChar (AF F) ℂ) {ι : Type} [Fintype ι]
    (θ : ι → (Ainf F ⊗[F] E →+* ℂ)) (l : ι → ℝ) (hP : IsPlaces σ ψ θ l) {n : ℕ} (g : ι → GL (Fin n) ℂ) :
    ∃ e : HermR (Ainf F) σ n ≃ₜ+ (ι → WR.E n), ⇑e = ybAll σ θ g := by
  obtain ⟨e, he⟩ := exists_hermHomeo σ hCM ψ θ l hP (fun i => (g i)⁻¹)
  exact ⟨e, funext fun S => funext fun i => he S i⟩
end PositivityTheory.SiegelWeilFormula.GReal
