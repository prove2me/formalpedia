-- Prove2me | solution 1 for GlobalTheory.HermitianSignatureForms.S_sim
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:29:52.411804+00:00
-- url     : https://prove2.me/submissions/af2463b1-514c-46d2-8787-1fbf6c052ce7

import Mathlib
import Definitions.hex_f5.hex_4c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointsNonemptyUnitaryRankOne
import Definitions.hex_10.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NegDefiniteHyperplaneOfSignatureOne
import Theorems.hex_64.hex_ac.Thm_GlobalTheory_HermitianSignatureForms_S_conj
import Theorems.hex_d9.hex_05.Thm_GlobalTheory_HermitianSignatureForms_S_smul_mat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.LKTrip GlobalTheory.LKMid GlobalTheory.LKCx
open scoped TensorProduct
open GlobalTheory GlobalTheory.HermitianSignatureForms
variable {n : ℕ}
namespace GlobalTheory.HermitianSignatureForms
theorem _root_.solution {H Y : Matrix (Fin n) (Fin n) ℂ} {s : ℝ} (h : Yᴴ * H * Y = (s : ℂ) • H) (x y : Fin n → ℂ) :
    S H (Y *ᵥ x) (Y *ᵥ y) = s * S H x y := by
  rw [← S_conj, h, S_smul_mat]
end GlobalTheory.HermitianSignatureForms
