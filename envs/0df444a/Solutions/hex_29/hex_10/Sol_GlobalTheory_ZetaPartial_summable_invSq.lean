-- Prove2me | solution 1 for GlobalTheory.ZetaPartial.summable_invSq
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:18:05.337952+00:00
-- url     : https://prove2.me/submissions/2fd24166-8ebe-4b57-8f60-82912cfccd79

import Mathlib
import Definitions.hex_40.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormEulerPolySubOneLe
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_1a.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalLFactorProductBounded
import Theorems.hex_fb.hex_8a.Thm_GlobalTheory_LFun_summable_rpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
noncomputable section
open GlobalTheory GlobalTheory.ZetaPartial
open Formalism.L2.Host (aboveF)
variable {E : Type} [Field E] [NumberField E]
theorem solution : Summable (invSq (E := E)) := by
  have h := GlobalTheory.LFun.summable_rpow (K := E) ∅ (σ := 2) one_lt_two
  exact (Equiv.subtypeUnivEquiv (fun w => Set.notMem_empty w)).summable_iff.1 h
