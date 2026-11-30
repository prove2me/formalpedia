-- Prove2me | solution 1 for GlobalTheory.Amp.NormalEx.point_facts
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T23:05:32.373533+00:00
-- url     : https://prove2.me/submissions/379a420f-1458-48da-91c5-a42580ca5b44

import Mathlib
import Definitions.hex_83.hex_1e.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_BlockAnti
import Definitions.hex_68.hex_29.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsotropicStabilizerRadicalStructure
import Definitions.hex_aa.hex_93.Def_Formalism_SharpRestriction_CuspSpanNormBounds_NormalizedLocalScale
import Definitions.hex_2e.hex_ed.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RootMeasBig
import Definitions.hex_d5.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsRadicalNormalFormPairOfFlags
import Theorems.hex_26.hex_c9.Thm_GlobalTheory_Amp_NormalEx_blockIdx_mono
import Theorems.hex_6d.hex_29.Thm_GlobalTheory_Amp_NormalEx_blockIdx_of_entry
import Theorems.hex_b4.hex_0f.Thm_GlobalTheory_Amp_NormalEx_entry_same
import Theorems.hex_0f.hex_36.Thm_GlobalTheory_Amp_NormalEx_entry_exists

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix Formalism.BasicNotions Formalism.QuantumDeterminants Formalism.MainNotions.S GlobalTheory.SgInf GlobalTheory.Amp GlobalTheory.Amp.Rad
open scoped InnerProductSpace ENNReal
open GlobalTheory GlobalTheory.Amp GlobalTheory.Amp.NormalEx
namespace GlobalTheory.Amp.NormalEx
theorem _root_.solution {r : ℕ} (p : Point ℂ (r + 1)) (Z : Matrix (Fin r) (Fin r) ℂ) (hZ : Z.det ≠ 0)
    (hn : ∀ a b : Fin r, ‖Z a b‖ = ‖ptEntry p.1 a.val b.val‖) :
    BlockAnti (fun a : Fin r => blockIdx p.1 a.val) Z ∧ (∀ a : Fin r, blockIdx p.1 a.val ≠ blockIdx p.1 r) ∧
      ∀ a : Fin r, ptEntry p.1 a.val r = 0 := by
  have hne : ∀ a b : Fin r, Z a b ≠ 0 → ptEntry p.1 a.val b.val ≠ 0 := fun a b h h' =>
    h (norm_eq_zero.1 (by rw [hn, h', norm_zero]))
  have hrow : ∀ a : Fin r, ∃ b : Fin r, ptEntry p.1 a.val b.val ≠ 0 := fun a => by
    by_contra hc
    push Not at hc
    exact hZ (Matrix.det_eq_zero_of_row_eq_zero a fun b => by
      by_contra h; exact hne a b h (hc b))
  have hrr : ptEntry p.1 r r ≠ 0 := by
    obtain ⟨i, hi, he⟩ := entry_exists p.1 p.2.1 r (by rw [p.2.2]; omega)
    rw [p.2.2] at hi
    by_cases h : i < r
    · obtain ⟨b, hb⟩ := hrow ⟨i, h⟩
      have := (entry_same p.1 i r i b.val he hb rfl).2
      have := b.2
      omega
    · obtain rfl : i = r := by omega
      exact he
  have hlast : ∀ a : Fin r, blockIdx p.1 a.val ≠ blockIdx p.1 r := fun a h => by
    obtain ⟨b, hb⟩ := hrow a
    have := (entry_same p.1 a.val b.val r r hb hrr h).2
    have := a.2
    have := b.2
    omega
  refine ⟨⟨fun a b h => blockIdx_mono _ _ _ h, hZ, fun a b h => blockIdx_of_entry _ _ _ (hne a b h),
    fun a b a' b' h h' hb => ?_⟩, hlast, fun a => ?_⟩
  · obtain ⟨e1, e2⟩ := entry_same p.1 _ _ _ _ (hne a b h) (hne a' b' h') hb
    refine ⟨by rw [hn, hn, e1], fun h => Fin.ext ?_, fun h => ?_⟩
    · have := congrArg Fin.val h; omega
    · have := Fin.lt_def.1 h; exact Fin.lt_def.2 (by omega)
  · by_contra h
    exact hlast a (blockIdx_of_entry _ _ _ h)
end GlobalTheory.Amp.NormalEx
