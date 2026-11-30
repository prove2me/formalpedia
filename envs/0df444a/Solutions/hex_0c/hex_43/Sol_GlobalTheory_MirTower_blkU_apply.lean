-- Prove2me | solution 1 for GlobalTheory.MirTower.blkU_apply
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T23:38:07.346276+00:00
-- url     : https://prove2.me/submissions/2bef76b2-5a28-4d51-9eab-e8c575293197

import Mathlib
import Definitions.hex_14.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WhittakerLawUpperTriangularUnipotentAdelic
import Definitions.hex_6c.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEqColGenMulBlkU
import Theorems.hex_ec.hex_cd.Thm_GlobalTheory_CuspGeneric_posM_block_entry


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
open GlobalTheory GlobalTheory.MirTower
variable {R : Type} [CommRing R] {a : ℕ}
namespace GlobalTheory.MirTower
theorem _root_.solution {n : ℕ} (y : UnipotentBlockColumnIndex a n n → R) (i k : Fin a) :
    (blkU y : GL (Fin a) R).val i k = (1 : Matrix (Fin a) (Fin a) R) i k +
      if h : (i : ℕ) < n ∧ n ≤ (k : ℕ) ∧ (k : ℕ) ≤ n then y ⟨(i, k), h⟩ else 0 := by
  rw [← posM_block_entry]; rfl
end GlobalTheory.MirTower
