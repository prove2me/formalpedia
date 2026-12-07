-- Prove2me | solution 1 for GlobalTheory.LevScalar.eq_one_of_congr
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T12:18:03.272058+00:00
-- url     : https://prove2.me/submissions/5f3e5f7f-7d22-4656-b0b1-bd0ba06c1d03

import Mathlib
import Definitions.hex_65.hex_86.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenScal
import Definitions.hex_96.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalLevelComponentsDoubleCosetsCongruenceStatement
import Definitions.hex_0b.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoverComparisonScalarEqOne
import Theorems.hex_85.hex_1c.Thm_GlobalTheory_IndefiniteRowSideFullHecke_UnusedSlot36_NoCommonZero_at


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.L2.Theta Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD ReciprocityTheory.ChartRestriction.G.AR.Inst ReciprocityTheory.ChartRestriction.G.AR.Up GlobalTheory.AllWt GlobalTheory.LevGeo GlobalTheory.LevPull GlobalTheory.FieldBC
open scoped ENNReal
open GlobalTheory GlobalTheory.LevScalar
open scoped Matrix
variable {E : Type} [Field E] [NumberField E] {r : ℕ}
namespace GlobalTheory.LevScalar
theorem _root_.solution (ζ : E) (hζ : ∀ φ : E →+* ℂ, ‖φ ζ‖ = 1) (M : ℕ) (hM : 3 ≤ M)
    (hi : IsIntegral ℤ ((ζ - 1) / M)) : ζ = 1 := by
  by_contra hne
  have hM0 : (M : E) ≠ 0 := Nat.cast_ne_zero.2 (by omega)
  have h0 : (⟨(ζ - 1) / M, hi⟩ : 𝓞 E) ≠ 0 := fun h =>
    div_ne_zero (sub_ne_zero.2 hne) hM0 (congrArg Subtype.val h)
  obtain ⟨φ, hφ⟩ := NumberField.exists_conjugate_one_le_norm h0
  have h1 : 1 ≤ ‖φ ((ζ - 1) / M)‖ := hφ
  have hMr : (3 : ℝ) ≤ M := by exact_mod_cast hM
  rw [map_div₀, norm_div, map_natCast, Complex.norm_natCast, le_div_iff₀ (by linarith), map_sub, map_one] at h1
  have h2 := norm_sub_le (φ ζ) 1
  rw [hζ, norm_one] at h2
  linarith
end GlobalTheory.LevScalar
