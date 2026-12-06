-- Prove2me | solution 1 for GlobalTheory.T.archimedean_selfdual_measure_pi
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T23:39:29.428482+00:00
-- url     : https://prove2.me/submissions/6ee84499-4f48-43d3-a5f3-27e19a103302

import Mathlib
import Definitions.hex_02.hex_05.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualMeasurePi
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Definitions.hex_ed.hex_e2.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ArchimedeanSelfdualMeasurePiStatement
import Theorems.hex_25.hex_1e.Thm_GlobalTheory_CompanionTheory_SW_selfDual_pi_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open HeckeCharacterZeroLocus.SiegelWeilU GlobalTheory.CompanionTheory.SW NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
set_option maxHeartbeats 1000000
namespace _root_.GlobalTheory.T
theorem _root_.solution : ∀ (F : Type) [Field F] [NumberField F], IsTotallyReal F → ∀ (ψ : AddChar (AF F) ℂ), IsCharAF F ψ → ∀ k : Measure (Ainf F), SelfDual k (fun s t => psiInf F ψ (s * t)) → ∀ (ι : Type) [Fintype ι], SelfDual (Measure.pi fun _ : ι => k) (fun x y => psiInf F ψ (x ⬝ᵥ y)) := by
  first | exact @GlobalTheory.CompanionTheory.SW.selfDual_pi_inf | exact GlobalTheory.CompanionTheory.SW.selfDual_pi_inf | (intros; apply GlobalTheory.CompanionTheory.SW.selfDual_pi_inf <;> assumption)
end _root_.GlobalTheory.T
