-- Prove2me | solution 1 for GlobalTheory.ThK.UnipDom.RatPt.invol_of_cm
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T06:54:20.92071+00:00
-- url     : https://prove2.me/submissions/f8042aca-aafa-4312-854d-a46ed4d83d11

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_13.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoC
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RationalUnipotentCoordinateSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.ThK.UnipDom
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.UnipDom GlobalTheory.ThK.UnipDom.RatPt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
local notation "fm" => GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.form
theorem solution {σ : E →ₐ[F] E} (h : IsCMExt F E σ) (e : E) : σ (σ e) = e := by
  have : 0 < Fintype.card (E →+* ℂ) := by rw [NumberField.Embeddings.card E ℂ]; exact Module.finrank_pos
  obtain ⟨τ⟩ := Fintype.card_pos_iff.mp this
  apply τ.injective
  rw [h.2.2.2, h.2.2.2, star_star]
