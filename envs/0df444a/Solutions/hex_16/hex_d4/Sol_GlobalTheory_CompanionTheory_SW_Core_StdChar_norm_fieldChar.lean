-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.SW.Core.StdChar.norm_fieldChar
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T01:19:19.850614+00:00
-- url     : https://prove2.me/submissions/72573fe0-6707-4060-ac8a-efffc23691ed

import Mathlib
import Definitions.hex_48.hex_97.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_CountData
import Definitions.hex_46.hex_a1.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_FiniteAdeleTopologyStatement
import Definitions.hex_da.hex_2b.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_StandardAdelicCharacter

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology GlobalTheory.CompanionTheory.SW.Core
open scoped ENNReal NNReal MatrixGroups
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.Core GlobalTheory.CompanionTheory.SW.Core.StdChar
variable (F : Type) [Field F] [NumberField F]
namespace GlobalTheory.CompanionTheory.SW.Core.StdChar
theorem _root_.solution (b : F) : ‖fieldChar F b‖ = 1 := by
  have : -(2 * Real.pi * Complex.I) * ((Algebra.trace ℚ F b : ℚ) : ℂ) =
      ((-(2 * Real.pi * (Algebra.trace ℚ F b : ℚ)) : ℝ) : ℂ) * Complex.I := by
    push_cast
    ring
  rw [fieldChar, this, Complex.norm_exp_ofReal_mul_I]
end GlobalTheory.CompanionTheory.SW.Core.StdChar
