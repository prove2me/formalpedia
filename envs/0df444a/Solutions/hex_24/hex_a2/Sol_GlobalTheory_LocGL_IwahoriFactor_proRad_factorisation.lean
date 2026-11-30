-- Prove2me | solution 1 for GlobalTheory.LocGL.IwahoriFactor.proRad_factorisation
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T17:12:27.347576+00:00
-- url     : https://prove2.me/submissions/8e2b82f8-59a0-4abc-ba52-e4da8d87d3a5

import Mathlib
import Definitions.hex_ad.hex_78.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_EmbedsLevelZeroDepthZero
import Definitions.hex_36.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsJLeviMulJPlus
import Theorems.hex_6d.hex_be.Thm_GlobalTheory_LocGL_IwahoriFactor_exists_jPlus_mul_KOne
import Theorems.hex_99.hex_a2.Thm_GlobalTheory_LocGL_IwahoriFactor_exists_KOne_mul_jPlus
import Theorems.hex_6b.hex_2c.Thm_GlobalTheory_LocGL_IwahoriFactor_proRad_eq_sup
import Theorems.hex_82.hex_11.Thm_GlobalTheory_LocGL_IwahoriFactor_plus_levi_minus
import Theorems.hex_87.hex_29.Thm_GlobalTheory_LocGL_IwahoriFactor_levi_plus_minus
import Theorems.hex_34.hex_26.Thm_GlobalTheory_LocGL_IwahoriFactor_plus_minus_levi
import Theorems.hex_db.hex_46.Thm_GlobalTheory_LocGL_IwahoriFactor_minus_levi_plus
import Theorems.hex_5d.hex_fe.Thm_GlobalTheory_LocGL_IwahoriFactor_levi_minus_plus
import Theorems.hex_d5.hex_74.Thm_GlobalTheory_LocGL_IwahoriFactor_minus_plus_levi
import Theorems.hex_89.hex_7e.Thm_GlobalTheory_LocGL_jMinus_le_proRad
import Theorems.hex_b2.hex_c6.Thm_GlobalTheory_LocGL_jPlus_le_proRad


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.SmGL GlobalTheory.SplitWeil ValuativeRel Matrix
open GlobalTheory GlobalTheory.LocGL GlobalTheory.LocGL.IwahoriFactor
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
  {α n : Type} {m : α → Type} [Fintype α] [LinearOrder α] [∀ a, Fintype (m a)] [∀ a, DecidableEq (m a)]
  [Fintype n] [DecidableEq n]
namespace GlobalTheory.LocGL.IwahoriFactor
theorem _root_.solution (e : (Σ a, m a) ≃ n) :
    proRad k e = KOne k n ⊔ jPlus k e ∧ jMinus k e ⊔ jLevi k e ⊔ jPlus k e = proRad k e ∧
    ∀ g ∈ proRad k e,
      ((∃ x ∈ KOne k n, ∃ u ∈ jPlus k e, g = x * u) ∧ ∃ u ∈ jPlus k e, ∃ x ∈ KOne k n, g = u * x) ∧
      (∃ c ∈ jMinus k e, ∃ d ∈ jLevi k e, ∃ u ∈ jPlus k e, g = c * d * u) ∧
      (∃ c ∈ jMinus k e, ∃ u ∈ jPlus k e, ∃ d ∈ jLevi k e, g = c * u * d) ∧
      (∃ d ∈ jLevi k e, ∃ c ∈ jMinus k e, ∃ u ∈ jPlus k e, g = d * c * u) ∧
      (∃ d ∈ jLevi k e, ∃ u ∈ jPlus k e, ∃ c ∈ jMinus k e, g = d * u * c) ∧
      (∃ u ∈ jPlus k e, ∃ c ∈ jMinus k e, ∃ d ∈ jLevi k e, g = u * c * d) ∧
      (∃ u ∈ jPlus k e, ∃ d ∈ jLevi k e, ∃ c ∈ jMinus k e, g = u * d * c) := by
  refine ⟨proRad_eq_sup e, le_antisymm
    (sup_le (sup_le (jMinus_le_proRad e) (jLevi_le_proRad e)) (jPlus_le_proRad e)) fun g hg => ?_, fun g hg =>
    ⟨⟨exists_KOne_mul_jPlus e hg, exists_jPlus_mul_KOne e hg⟩, minus_levi_plus e hg, minus_plus_levi e hg,
      levi_minus_plus e hg, levi_plus_minus e hg, plus_minus_levi e hg, plus_levi_minus e hg⟩⟩
  obtain ⟨c, hc, d, hd, u, hu, rfl⟩ := minus_levi_plus e hg
  exact Subgroup.mul_mem_sup (Subgroup.mul_mem_sup hc hd) hu
end GlobalTheory.LocGL.IwahoriFactor
