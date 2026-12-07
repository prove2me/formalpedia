-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.NewformLiftCuspidality.continuous_unipotentGL2
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-06T11:57:23.048671+00:00
-- url     : https://prove2.me/submissions/67b05805-97e7-4012-b8ab-d7bedaf77ce1

import Mathlib
import Definitions.hex_f8.hex_e7.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_VerticalStrips_UnramifiedEulerProductIntegral
import Definitions.hex_73.hex_5e.Def_GroundTheory_AutomorphicForms_CompactAbelianCharacters
import Definitions.hex_1a.hex_7c.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharDual
import Definitions.hex_9f.hex_00.Def_GroundTheory_GlobalFields_TateThesis_AdeleScaling
import Definitions.hex_ed.hex_0f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_NewformLiftCuspidality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Matrix Filter Topology
open GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.GL2Classical (realEmb realPart Gamma0Level archLift)
open GroundTheory.Automorphic.Reduction (finAt infAt maxCompact)
open scoped NumberField.AdeleRing ValuativeRel ENNReal ComplexConjugate
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NewformLiftCuspidality
open Ad3 Ad3.R
theorem solution : Continuous (uni2 : 𝔸[ℚ] → G2) := by 
  rw [Units.continuous_iff]
  refine ⟨continuous_pi fun i => continuous_pi fun j => ?_, continuous_pi fun i => continuous_pi fun j => ?_⟩
  · fin_cases i <;> fin_cases j <;> simp [uni2] <;> fun_prop
  · fin_cases i <;> fin_cases j <;> simp [uni2] <;> fun_prop
