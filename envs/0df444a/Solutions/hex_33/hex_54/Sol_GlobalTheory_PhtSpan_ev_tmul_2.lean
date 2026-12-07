-- Prove2me | solution 2 for GlobalTheory.PhtSpan.ev_tmul
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T15:27:02.072849+00:00
-- url     : https://prove2.me/submissions/4a301d13-673d-4f25-9931-15c4828d4403

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_35.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_EqZeroOfForallMemFilV
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSpanningFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct Module
noncomputable section
open GlobalTheory GlobalTheory.PhtSpan
open GlobalTheory.DRFil
variable {Q F LL : Type} [Field Q] [CharZero Q] [Field F] [Algebra Q F] [FiniteDimensional Q F]
  [Field LL] [Algebra Q LL]
theorem solution (τ : F →ₐ[Q] LL) (a : LL) (c : F) : ev τ (a ⊗ₜ[Q] c) = a * τ c := by 
  first | rfl | exact Iff.rfl | (ext; rfl) | simp
