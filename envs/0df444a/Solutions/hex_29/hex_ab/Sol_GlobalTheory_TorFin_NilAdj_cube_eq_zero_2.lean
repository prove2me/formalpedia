-- Prove2me | solution 2 for GlobalTheory.TorFin.NilAdj.cube_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T17:48:06.504763+00:00
-- url     : https://prove2.me/submissions/01b6c1f8-f78f-44ab-beb6-13dd97c10782

import Mathlib
import Definitions.hex_96.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MemNilRad
import Definitions.hex_a9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NilradicalAdjointExpStable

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
noncomputable section
open GlobalTheory GlobalTheory.TorFin GlobalTheory.TorFin.NilAdj
namespace GlobalTheory.TorFin.NilAdj
theorem _root_.solution {n : ℕ} {J Y : Matrix (Fin n) (Fin n) ℂ} {x : Fin n → ℂ} (hY : Y ∈ nilRad J x) :
    Y * Y * Y = 0 := by
  obtain ⟨h1, h2, h3⟩ := hY
  apply Matrix.mulVec_injective
  funext v
  have hv : (star x ᵥ* J) ⬝ᵥ (Y *ᵥ v) = 0 := by rw [dotProduct_mulVec, h2, zero_dotProduct]
  obtain ⟨a, ha⟩ := h3 _ hv
  rw [← mulVec_mulVec, ← mulVec_mulVec, ha, mulVec_smul, h1, smul_zero, zero_mulVec]
end GlobalTheory.TorFin.NilAdj
