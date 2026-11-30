-- Prove2me | solution 1 for GlobalTheory.Mom.Standing.isDSAt_add
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T17:16:45.755849+00:00
-- url     : https://prove2.me/submissions/d57e8872-080e-48c7-a2ec-a34336982559

import Mathlib
import Definitions.hex_a8.hex_ba.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_SubsingletonIdxZero
import Definitions.hex_12.hex_62.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_PrCloudAddPrNode
import Theorems.hex_a7.hex_85.Thm_GlobalTheory_Mom_InPP_mono
import Theorems.hex_85.hex_29.Thm_GlobalTheory_Mom_InPP_add_wtI
import Theorems.hex_26.hex_9a.Thm_GlobalTheory_Mom_IsRange_mono
import Theorems.hex_70.hex_70.Thm_GlobalTheory_Mom_Setup_mono
import Theorems.hex_e3.hex_43.Thm_GlobalTheory_Mom_Standing_mono
import Theorems.hex_3f.hex_be.Thm_GlobalTheory_Mom_Standing_isHCParam
import Theorems.hex_cf.hex_a4.Thm_Formalism_BasicNotions_Loc_GoodCoef_mono
import Theorems.hex_59.hex_bc.Thm_GlobalTheory_Mom_InPP_isHCParam


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix MeasureTheory Finset Formalism.QuantumDeterminants Formalism.MainNotions.S
open scoped InnerProductSpace ENNReal
noncomputable section
open GlobalTheory GlobalTheory.Mom
variable {k r : ℕ}
attribute [instance] Flag.nG Flag.iP
variable {c Ch Cg C₀ bv h q : ℝ} {P : Mat k r} {lam μ : Fin (2 * r + k + 1) → ℝ}
  {R : (Fin (2 * r + k + 1) → ℝ) → HRep k r}
open GlobalTheory.Mom.Standing
namespace GlobalTheory.Mom.Standing
theorem _root_.solution (H : Standing k r c Ch Cg C₀ P lam bv h q R) (hμ : InPP lam q μ) (dual : Bool) {l : ℕ}
    (hl : l ≤ r + 1) (I : Idx k r l) :
    IsHCParam (μ + wtI dual I) ∧ (R (μ + wtI dual I)).IsDSAt P (μ + wtI dual I) := by
  have hl' : (l : ℝ) ≤ r + 1 := by exact_mod_cast hl
  have := (hμ.add_wtI dual I).mono (show q + l ≤ q + r + 2 by linarith)
  exact ⟨H.isHCParam this, H.2.2.2.2.2.2.2.2.2 _ this⟩
end GlobalTheory.Mom.Standing
