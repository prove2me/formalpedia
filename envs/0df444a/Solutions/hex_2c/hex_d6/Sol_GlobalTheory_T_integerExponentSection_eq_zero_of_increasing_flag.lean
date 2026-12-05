-- Prove2me | solution 1 for GlobalTheory.T.integerExponentSection_eq_zero_of_increasing_flag
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T08:51:42.155141+00:00
-- url     : https://prove2.me/submissions/a887e955-e86e-41c0-9c79-d6eeaedf42c5

import Mathlib
import Definitions.hex_67.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlag
import Definitions.hex_7d.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsProbabilityMeasureMuPart
import Definitions.hex_5e.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegerExponentSectionEqZeroOfIncreasingFlagStatement
import Theorems.hex_dd.hex_62.Thm_GlobalTheory_IncrZero_secZ_eq_zero_of_lt
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AllWt
set_option maxHeartbeats 1000000
theorem solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (e : Ix Dw → ℤ) (τ : E →+* ℂ) (i j : Fin (Dw.mult τ)), i < j → e (some ⟨τ, i⟩) < e (some ⟨τ, j⟩) → ∀ f ∈ secZ Xo c e, f = 0 := by
  first | exact @GlobalTheory.IncrZero.secZ_eq_zero_of_lt | exact GlobalTheory.IncrZero.secZ_eq_zero_of_lt | (intros; apply GlobalTheory.IncrZero.secZ_eq_zero_of_lt <;> assumption)
