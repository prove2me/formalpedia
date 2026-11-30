-- Prove2me | solution 1 for Formalism.MainNotions.G.SymmetricFormBlocks.coarseC_lower
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T20:34:36.482137+00:00
-- url     : https://prove2.me/submissions/e04a2726-a5c9-4b5e-a090-02883e5db959

import Definitions.hex_3a.hex_33.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_KappaZeroNonneg
import Definitions.hex_c0.hex_d2.Def_Formalism_SharpRestriction_GrowthBounds_MonomialFactorials_CoarseCLower
import Theorems.hex_51.hex_7a.Thm_Formalism_MainNotions_G_EpDef_le
import Theorems.hex_c3.hex_34.Thm_Formalism_MainNotions_G_KapIDef_le


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.SymmetricFormBlocks
open MvPolynomial Finset Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.MainNotions.G.CountingStatementReduction
variable {C0 CE1 CE2 : ℝ} {X : flipOneThree.Inst}
variable (hS : SegFacts C0 CE1 CE2 X)
include hS
namespace Formalism.MainNotions.G.SymmetricFormBlocks
theorem _root_.solution (aTop : Fin X.s → ℕ) (b : SegBlock X.s X.r) (hD : DigitsOK X.p (X.S C0 CE1 CE2) aTop b)
    (i : Fin X.s) :
    (aTop i : ℝ) - ((X.r : ℝ) + 1) * ((X.S C0 CE1 CE2).P X.p i : ℝ) ≤
      (coarseC X.p (X.S C0 CE1 CE2) aTop b i : ℝ) * ((X.S C0 CE1 CE2).P X.p i : ℝ) := by
  set P := (X.S C0 CE1 CE2).P X.p i
  have hP : 1 ≤ P := hS.P1 i
  obtain ⟨h1, -, h3⟩ := hD
  obtain ⟨hle, hdvd⟩ := h3 i
  have e : coarseC X.p (X.S C0 CE1 CE2) aTop b i * P = aTop i - ∑ c, b.ry i c := Nat.div_mul_cancel hdvd
  have hρ : ∑ c, b.ry i c ≤ (X.r + 1) * P := by
    calc ∑ c, b.ry i c ≤ ∑ _c : Fin (X.r + 1), P := Finset.sum_le_sum fun c _ => (h1 i c).2.le
      _ = (X.r + 1) * P := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have e2 : ((coarseC X.p (X.S C0 CE1 CE2) aTop b i : ℕ) : ℝ) * (P : ℝ) = (aTop i : ℝ) - ((∑ c, b.ry i c : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, e, Nat.cast_sub hle]
  rw [e2]
  have : ((∑ c, b.ry i c : ℕ) : ℝ) ≤ ((X.r : ℝ) + 1) * (P : ℝ) := by exact_mod_cast hρ
  linarith
end Formalism.MainNotions.G.SymmetricFormBlocks
