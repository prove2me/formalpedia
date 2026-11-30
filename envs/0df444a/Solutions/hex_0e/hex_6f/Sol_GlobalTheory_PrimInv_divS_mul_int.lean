-- Prove2me | solution 1 for GlobalTheory.PrimInv.divS_mul_int
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-27T12:07:08.907652+00:00
-- url     : https://prove2.me/submissions/2ce4238a-387a-41d4-8cc5-15a04b8ff864

import Mathlib
import Definitions.hex_cb.hex_c8.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ApplyEqOfMemAdjoin
import Definitions.hex_1e.hex_4a.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsTopWTopWOfExists
import Definitions.hex_6d.hex_49.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValuationSubringNonunitsPowModEqZeroStatement
import Definitions.hex_30.hex_13.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PrimitiveHahnSeriesInvertibleModPrimePow
import Theorems.hex_4a.hex_e7.Thm_GlobalTheory_PrimInv_coeff_mul_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups
open GlobalTheory.KZ GlobalTheory.Glue GlobalTheory.K5 GlobalTheory.KummerEisensteinGalois
noncomputable section
open GlobalTheory GlobalTheory.PrimInv
variable {Ω : Type} [Field Ω]
variable {A : ValuationSubring Ω}
namespace GlobalTheory.PrimInv
theorem _root_.solution {c : Ω} {Y Z : HahnSeries ℚ Ω} (hY : DivS A c Y) (hZ : IntS A Z) : DivS A c (Y * Z) :=
  coeff_mul_of Y Z (fun a => ∃ z ∈ A, a = c * z) (· ∈ A) (fun a => ∃ z ∈ A, a = c * z)
    ⟨0, zero_mem A, by simp⟩ (fun _ _ ⟨z, hz, e⟩ ⟨w, hw, f⟩ => ⟨z + w, add_mem hz hw, by rw [e, f]; ring⟩)
    hY hZ (fun _ b ⟨z, hz, e⟩ hb => ⟨z * b, mul_mem hz hb, by rw [e]; ring⟩)
end GlobalTheory.PrimInv
