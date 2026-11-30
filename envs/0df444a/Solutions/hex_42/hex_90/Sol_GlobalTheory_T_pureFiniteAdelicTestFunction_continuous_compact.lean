-- Prove2me | solution 1 for GlobalTheory.T.pureFiniteAdelicTestFunction_continuous_compact
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T13:16:47.58213+00:00
-- url     : https://prove2.me/submissions/083f56da-5632-4c18-baf6-c95ab8cfa5f1

import Mathlib
import Definitions.hex_95.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PureFiniteAdelicTestFunctionContinuousCompact
import Mathlib
import Definitions.hex_15.hex_c4.Def_Formalism_SharpRestriction_GlobalSchurBounds_StandardLattice
import Definitions.hex_87.hex_42.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PureFiniteAdelicTestFunctionContinuousCompactStatement
import Theorems.hex_ea.hex_3d.Thm_GlobalTheory_isPureFin_continuous_hasCompactSupport


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped TensorProduct ENNReal
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (d M n : ℕ) (b : Module.Basis (Fin d) F E) (Φf : (Fin n → Fin M → Af F ⊗[F] E) → ℂ) (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ), IsPureFin b Φf Φv → Continuous Φf ∧ HasCompactSupport Φf := by
  first | exact @GlobalTheory.isPureFin_continuous_hasCompactSupport | exact GlobalTheory.isPureFin_continuous_hasCompactSupport | (intros; apply GlobalTheory.isPureFin_continuous_hasCompactSupport <;> assumption)
end _root_.GlobalTheory.T
