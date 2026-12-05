-- Prove2me | solution 1 for GlobalTheory.T.schwartzBruhat_mem_span_coordinateBox_indicators
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:41:25.599724+00:00
-- url     : https://prove2.me/submissions/7a3685f7-f4ff-430f-9be7-ca0221b2cf1a

import Mathlib
import Definitions.hex_de.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatMemSpanCoordinateBoxIndicators
import Mathlib
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_db.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzBruhatMemSpanCoordinateBoxIndicatorsStatement
import Theorems.hex_b9.hex_37.Thm_GlobalTheory_BoxDecomp_mem_span_boxes
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped GlobalTheory.VacAny
set_option maxHeartbeats 1000000
theorem solution : ∀ (F : Type) [Field F] [NumberField F] (v : Pl F) (κ : Type) [Fintype κ] (φ : (κ → Fv F v) → ℂ), φ ∈ SB (κ → Fv F v) → ∃ N₀ : ℕ, ∀ N ≥ N₀, φ ∈ Submodule.span ℂ (Set.range fun c : κ → Fv F v => Set.indicator {x : κ → Fv F v | ∀ i, Valued.v (x i - c i) ≤ WithZero.exp (-(N : ℤ))} (1 : (κ → Fv F v) → ℂ)) := by
  first | exact @GlobalTheory.BoxDecomp.mem_span_boxes | exact GlobalTheory.BoxDecomp.mem_span_boxes | (intros; apply GlobalTheory.BoxDecomp.mem_span_boxes <;> assumption)
