-- Prove2me | solution 1 for GlobalTheory.KummerEisensteinGalois.Smoothing.diagGL_mul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-27T12:02:26.477312+00:00
-- url     : https://prove2.me/submissions/b5cb4c33-1586-4480-9099-7bbd9def434d

import Mathlib
import Definitions.hex_23.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Foundations_Integral
import Definitions.hex_c8.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PieceUnitSetEqSmoothingMulPieceRaw
import Theorems.hex_74.hex_14.Thm_GlobalTheory_KummerEisensteinGalois_Smoothing_not_dvd_val_iff_isUnit
import Theorems.hex_c2.hex_47.Thm_GlobalTheory_KummerEisensteinGalois_Smoothing_diagGL_mul_zero
import Theorems.hex_e1.hex_5b.Thm_GlobalTheory_KummerEisensteinGalois_Smoothing_diagGL_mul_one

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical
open GlobalTheory GlobalTheory.KummerEisensteinGalois GlobalTheory.KummerEisensteinGalois.Smoothing
variable {K : Type*} [Field K] [CharZero K]
namespace GlobalTheory.KummerEisensteinGalois.Smoothing
theorem _root_.solution {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (u v : (ZMod (p ^ n))ˣ)
    (γ : GL (Fin 2) (ZMod (p ^ n))) : diagGL u v * γ ∈ unitSet p n ↔ γ ∈ unitSet p n := by
  simp only [unitSet, Finset.mem_filter, Finset.mem_univ, true_and, not_dvd_val_iff_isUnit hn,
    diagGL_mul_zero, diagGL_mul_one, Units.isUnit_units_mul]
end GlobalTheory.KummerEisensteinGalois.Smoothing
