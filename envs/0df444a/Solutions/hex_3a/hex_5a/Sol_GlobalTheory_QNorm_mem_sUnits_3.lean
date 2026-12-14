-- Prove2me | solution 3 for GlobalTheory.QNorm.mem_sUnits
-- status  : ACCEPTED   (prove)
-- author  : @もち
-- created : 2026-12-14T07:10:29.503839+00:00
-- url     : https://prove2.me/submissions/fab1ba2b-fbc6-42ea-a066-8fef158da684

import Mathlib
import Definitions.hex_e1.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_AdelicHermitianForms_SqSubLeNormSub
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 120000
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
  try intros
  first | exact Iff.rfl | tauto | simp | simp_all | (constructor <;> intro h <;> simp_all)
