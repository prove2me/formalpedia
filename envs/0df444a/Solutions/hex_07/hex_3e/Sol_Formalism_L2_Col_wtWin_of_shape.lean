-- Prove2me | solution 1 for Formalism.L2.Col.wtWin_of_shape
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T01:15:33.997449+00:00
-- url     : https://prove2.me/submissions/3e2c4200-9a15-414b-9ca4-e678c57b3fb5

import Mathlib
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
import Definitions.hex_9f.hex_d8.Def_Formalism_LocalToGlobal_Columns_BaseLemmas
import Definitions.hex_f8.hex_4c.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleWeightMiddleEntries
import Definitions.hex_57.hex_1f.Def_Formalism_LocalToGlobal_Columns_BrwLastNeZero
import Theorems.hex_b7.hex_2f.Thm_Formalism_L2_Col_brw_k_ge
import Theorems.hex_9d.hex_4b.Thm_Formalism_L2_Col_HCShape_c1
import Theorems.hex_95.hex_08.Thm_Formalism_L2_Col_HCShape_c2
import Theorems.hex_6b.hex_b6.Thm_Formalism_L2_Col_HCShape_last_nonneg
import Theorems.hex_13.hex_d8.Thm_Formalism_L2_Col_HCShape_last_le
import Theorems.hex_b0.hex_10.Thm_Formalism_L2_Col_HCShape_c3
import Theorems.hex_b5.hex_d8.Thm_Formalism_L2_Col_HCShape_c4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLattices.TraceIntegrality
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R)
variable {W}
variable {u : Pr.Word} {a b' S : ℝ}
namespace Formalism.L2.Col
theorem _root_.solution (h : HCShape W u a b' S) {C₀ : ℝ} (hC : 2 ≤ C₀) : WtWin W u C₀ a b' S where
  top := h.top
  top_wt := h.c1
  top_plus := h.c2
  oth_plus := h.c3
  oth_wt τ hτ := by
    have h1 := h.c4 τ hτ
    have hk := brw_k_ge R
    have h4 := h.k_le
    have : 0 ≤ (R.k : ℝ) * S := by nlinarith
    nlinarith
  oth_last τ hτ := by
    have f1 := h.last_nonneg τ hτ
    have f2 := h.last_le τ
    have hk := brw_k_ge R
    have h4 := h.k_le
    rw [abs_le]
    constructor <;> nlinarith
end Formalism.L2.Col
