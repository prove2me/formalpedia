-- Prove2me | solution 2 for GlobalTheory.CompanionTheory.TateRes.pr_eq_diagonal
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:09:32.891139+00:00
-- url     : https://prove2.me/submissions/7ed814e0-30ee-4fe5-bc3e-1f9393ea34b4

import Mathlib
import Definitions.hex_0b.hex_13.Def_Development_WeilBound_RepresentationTheoryGL_SiegelWeilProof_BaseOneSide_PsiSide
import Definitions.hex_17.hex_19.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TateIntegralFormula
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Filter GroundTheory.Global GroundTheory.Global.IdeleGroup PositivityTheory.Rg.Base1
open scoped ENNReal NNReal NumberField.AdeleRing
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.TateRes
variable {F : Type} [Field F] [NumberField F]
theorem solution (t : Fˣ) : pr t = diagonal F t := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
