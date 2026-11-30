-- Prove2me | solution 1 for GlobalTheory.Hk.CommTD.slash_tri
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T16:30:55.188075+00:00
-- url     : https://prove2.me/submissions/79c24b6b-3a9b-4dbd-9d63-f6131649d097

import Mathlib
import Definitions.hex_a7.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Foundations_PetEqRelIndexMulPetProd
import Definitions.hex_39.hex_95.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsMulOfDetZero
import Definitions.hex_54.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_HeckeOperatorCommutesDiamond
import Theorems.hex_aa.hex_33.Thm_GlobalTheory_Hk_CommTD_repG_val
import Theorems.hex_c0.hex_9e.Thm_GlobalTheory_Hk_CommTD_repG_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane ModularForm CongruenceSubgroup MeasureTheory
open scoped MatrixGroups ModularForm Manifold
noncomputable section
open GlobalTheory GlobalTheory.Hk GlobalTheory.Hk.CommTD
namespace GlobalTheory.Hk.CommTD
theorem _root_.solution {q : ℕ} (hq : 0 < q) (k : ℤ) (w : SL(2, ℤ)) (g : ℍ → ℂ) (u : Fin q) (z : ℍ) :
    (g ∣[k] repG hq w (some u)) z = (q : ℂ)⁻¹ * g (ofComplex (((z : ℂ) + (u : ℕ)) / q)) := by
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  have hpos : 0 < (repG hq w (some u)).det.val := by rw [repG_det]; exact_mod_cast hq
  rw [slash_apply, UpperHalfPlane.σ, if_pos hpos, repG_det, ← ofComplex_apply (repG hq w (some u) • z),
    coe_smul_of_det_pos hpos]
  simp [num, denom, repG_val, rep, tri, zpow_sub₀ hq0]
  field_simp
end GlobalTheory.Hk.CommTD
