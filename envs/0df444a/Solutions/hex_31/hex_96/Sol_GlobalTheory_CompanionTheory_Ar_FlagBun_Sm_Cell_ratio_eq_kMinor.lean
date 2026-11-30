-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell.ratio_eq_kMinor
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T10:10:21.068733+00:00
-- url     : https://prove2.me/submissions/2b742add-b557-47fc-8df6-3544aa59df34

import Mathlib
import Definitions.hex_0a.hex_a6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProdUpdateDiv
import Definitions.hex_73.hex_e7.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_DetMulExpand
import Definitions.hex_f0.hex_17.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUnitOfSumEqOne
import Theorems.hex_cc.hex_9a.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_kMinor_mul_upper
import Theorems.hex_46.hex_03.Thm_GlobalTheory_CompanionTheory_Ar_FlagBun_Sm_Cell_kMinor_lower_lead

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
open GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.FlagBun GlobalTheory.CompanionTheory.Ar.FlagBun.Sm
namespace GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
theorem _root_.solution {F : Type} [Field F] {r : ℕ} (Y C V : Matrix (Fin r) (Fin r) F)
    (hC : ∀ l k, k < l → C l k = 0) (hV0 : ∀ l k, l < k → V l k = 0) (hV1 : ∀ l, V l l = 1)
    (h : Y * C = V) (k : ℕ) (hk : k ≤ r) (I : Fin k → Fin r) (h0 : kMinor Y k hk (Fin.castLE hk) ≠ 0) :
    kMinor Y k hk I / kMinor Y k hk (Fin.castLE hk) = kMinor V k hk I := by
  have h1 := kMinor_lower_lead V hV0 hV1 k hk
  rw [← h, kMinor_mul_upper Y C hC] at h1
  rw [← h, kMinor_mul_upper Y C hC, div_eq_iff h0]
  linear_combination (-(kMinor Y k hk I)) * h1
end GlobalTheory.CompanionTheory.Ar.FlagBun.Sm.Cell
