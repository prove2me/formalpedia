-- Prove2me | solution 1 for GlobalTheory.LocalNormProd.exists_nnnorm_eq_inv_pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T19:15:09.895163+00:00
-- url     : https://prove2.me/submissions/ef474d87-4bb5-46cd-96d2-6eb65d74e766

import Mathlib
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_5d.hex_63.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteAdeleNormProductInteger
import Theorems.hex_29.hex_3a.Thm_GlobalTheory_LocalNormProd_exists_nnnorm_eq_zpow

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal ENNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.Doubling
open GlobalTheory GlobalTheory.LocalNormProd
variable {F : Type} [Field F] [NumberField F] (v : HeightOneSpectrum (𝓞 F))
namespace GlobalTheory.LocalNormProd
theorem _root_.solution (x : Fv F v) (hx : x ≠ 0) (h1 : ‖x‖₊ ≤ 1) :
    ∃ e : ℕ, ‖x‖₊ = ((Ideal.absNorm v.asIdeal : ℝ≥0) ^ e)⁻¹ := by
  obtain ⟨n, hn⟩ := exists_nnnorm_eq_zpow v x hx
  have hq := NumberField.HeightOneSpectrum.one_lt_absNorm_nnreal v
  rw [hn, zpow_le_one_iff_right₀ hq] at h1
  refine ⟨(-n).toNat, ?_⟩
  rw [hn, ← zpow_natCast, ← zpow_neg, Int.toNat_of_nonneg (by omega), neg_neg]
end GlobalTheory.LocalNormProd
