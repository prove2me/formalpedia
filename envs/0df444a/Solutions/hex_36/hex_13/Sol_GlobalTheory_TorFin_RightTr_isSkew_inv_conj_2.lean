-- Prove2me | solution 2 for GlobalTheory.TorFin.RightTr.isSkew_inv_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T18:45:47.591513+00:00
-- url     : https://prove2.me/submissions/9e0b4196-7ea9-47d1-8b00-d9dd4c1dcca8

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_4e.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RightTranslationIntertwinesLie
import Theorems.hex_0f.hex_7e.Thm_GlobalTheory_TorFin_RightTr_isUnit_det_of_isUni
import Theorems.hex_a0.hex_e4.Thm_GlobalTheory_TorFin_RightTr_isSkew_conj_of

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.TorFin
open scoped ContDiff
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.RightTr
variable {n : ℕ} {G : Type} [Group G] {J : Matrix (Fin n) (Fin n) ℂ} {s : Matrix (Fin n) (Fin n) ℂ → G}
namespace GlobalTheory.TorFin.RightTr
theorem _root_.solution (hJ : IsUnit J.det) {u Z : Matrix (Fin n) (Fin n) ℂ} (hu : IsUni J u) (hZ : IsSkew J Z) :
    IsSkew J (u⁻¹ * Z * u) := by
  have hd := isUnit_det_of_isUni hJ hu
  have := isSkew_conj_of (W := Z) (Z := u⁻¹ * Z * u) hu
    (by rw [mul_assoc, mul_nonsing_inv_cancel_left _ _ hd])
  unfold IsSkew at *
  rw [← this, hZ, mul_zero, zero_mul]
end GlobalTheory.TorFin.RightTr
