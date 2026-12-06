-- Prove2me | solution 2 for GlobalTheory.BSP.DiscZero.norm_inv_pow_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-05T18:46:19.176321+00:00
-- url     : https://prove2.me/submissions/074ac9ef-56cd-43af-9b8e-a17addf73e24

import Mathlib
import Definitions.hex_e2.hex_10.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsStratHom
import Definitions.hex_5b.hex_ec.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__BhattScholzeIntegral_d879f240b77b1e29
import Definitions.hex_e4.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionBasicPropertiesStatement
import Definitions.hex_6c.hex_94.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ClosedDiscGaugeCompletionZeroOneProperties
import Theorems.hex_33.hex_be.Thm_GlobalTheory_BSP_DiscZero_l_pos
import Theorems.hex_80.hex_f7.Thm_GlobalTheory_BSP_DiscZero_l_mul_inv
import Theorems.hex_22.hex_5d.Thm_GlobalTheory_BSP_DiscZero_norm_l_pow_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct PowerSeries GlobalTheory.Prism GlobalTheory.BKReal GlobalTheory.Per GlobalTheory.BSP
open scoped Formalism.Per NNReal
noncomputable section
open GlobalTheory GlobalTheory.BSP GlobalTheory.BSP.DiscZero
variable {l : ℕ} [hl : Fact l.Prime] {k : Type} [Field k] [CharP k l] [PerfectRing k l]
local notation "𝕎k" => WittVector l k
local notation "Pk" => PreDisc l (0 : WittVector l k) 1
local notation "Dk" => Disc l (0 : WittVector l k) 1
local notation "sI" => IsLocalization.Away.invSelf (S := PreDisc l (0 : WittVector l k) 1) (l : WittVector l k)
omit [CharP k l] [PerfectRing k l]
namespace GlobalTheory.BSP.DiscZero
theorem _root_.solution (n : ℕ) (y : Pk) : ‖sI ^ n * y‖ = ‖y‖ * (l : ℝ) ^ n := by
  have h := norm_l_pow_mul n (sI ^ n * y)
  rw [← mul_assoc, ← mul_pow, l_mul_inv, one_pow, one_mul] at h
  rw [h, div_mul_cancel₀ _ (pow_ne_zero _ l_pos.ne')]
end GlobalTheory.BSP.DiscZero
