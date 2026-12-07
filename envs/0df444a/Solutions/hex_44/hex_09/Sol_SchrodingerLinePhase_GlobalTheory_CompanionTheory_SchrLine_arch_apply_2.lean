-- Prove2me | solution 2 for SchrodingerLinePhase.GlobalTheory.CompanionTheory.SchrLine.arch_apply
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T04:56:41.531036+00:00
-- url     : https://prove2.me/submissions/c7a895db-ea9b-4452-87db-2f3a826656bd

import Mathlib
import Definitions.hex_d7.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwoMulInvOf
import Definitions.hex_7b.hex_48.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsArchimedeanExponentsAdeleCharacter
import Definitions.hex_8b.hex_82.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ContinuousBdGen
import Definitions.hex_ce.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasDerivAtSchrodingerLinePureTensorZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open SchrodingerLinePhase
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.SWQ GlobalTheory.ThetaTransform
open scoped Matrix Classical
noncomputable section
open SchrodingerLinePhase.GlobalTheory SchrodingerLinePhase.GlobalTheory.CompanionTheory SchrodingerLinePhase.GlobalTheory.CompanionTheory.SchrLine
variable {F : Type} [Field F] [NumberField F] {N : ℕ}
theorem solution (x : AF F) : arch x = InfiniteAdeleRing.ringEquiv_mixedSpace F x.1 := by 
  rfl
