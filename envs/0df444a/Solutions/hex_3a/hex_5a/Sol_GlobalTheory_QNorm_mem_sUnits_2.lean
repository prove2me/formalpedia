-- Prove2me | solution 2 for GlobalTheory.QNorm.mem_sUnits
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-07T06:49:03.714995+00:00
-- url     : https://prove2.me/submissions/bf99479c-5c5c-4a06-aa2e-33c15aa147d2

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open scoped WithZero
noncomputable section
open GlobalTheory GlobalTheory.QNorm
variable (F : Type) [Field F] [NumberField F]
theorem solution (S : Finset (HeightOneSpectrum (𝓞 F))) (x : Fˣ) :
    x ∈ sUnits F S ↔ ∀ v : HeightOneSpectrum (𝓞 F), v ∉ S → v.valuation F (x : F) = 1 := by 
  exact Iff.rfl
