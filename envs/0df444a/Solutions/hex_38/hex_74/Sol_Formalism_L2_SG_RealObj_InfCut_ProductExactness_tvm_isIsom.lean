-- Prove2me | solution 1 for Formalism.L2.SG.RealObj.InfCut.ProductExactness.tvm_isIsom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-03T15:04:21.644829+00:00
-- url     : https://prove2.me/submissions/3b3db2b0-5674-423a-bac5-51731e629c56

import Mathlib
import Definitions.hex_e3.hex_2f.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ProductExactness
import Definitions.hex_ca.hex_a5.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_UnitaryIsometries
import Definitions.hex_c2.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFrameWZeroExists
import Theorems.hex_45.hex_b2.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_fsum_r
import Theorems.hex_73.hex_e0.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_fsum_l
import Theorems.hex_67.hex_3c.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_tvm_apply
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_61.hex_4f.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_add_l
import Theorems.hex_5c.hex_96.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_add_r
import Theorems.hex_85.hex_2c.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_cj
import Theorems.hex_ba.hex_f7.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_smul_l
import Theorems.hex_88.hex_d0.Thm_Formalism_L2_SG_RealObj_InfCut_ProductExactness_hJ_smul_r


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open scoped ComplexConjugate ComplexOrder
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.ProductExactness
open Formalism.L2.SG.HidaSetting Formalism.L2.SG.RealObj.InfCut.UnitaryIsometries
variable {n : ℕ} (ε : Fin n → Bool) {ι : Type} [Fintype ι] [DecidableEq ι]
namespace Formalism.L2.SG.RealObj.InfCut.ProductExactness
theorem _root_.solution (u : ι → Fin n → ℂ) (ξ : ι → ℂ) (horth : ∀ a b, a ≠ b → hJ ε (u a) (u b) = 0)
    (hξ : ∀ b, ξ b + conj (ξ b) = ξ b * conj (ξ b) * hJ ε (u b) (u b)) : IsIsom ε (tvm ε u ξ) := by
  intro x y
  have hsl : ∀ a a' b : Fin n → ℂ, hJ ε (a - a') b = hJ ε a b - hJ ε a' b := by
    intro a a' b
    rw [sub_eq_add_neg, ← neg_one_smul ℂ a', hJ_add_l, hJ_smul_l, map_neg, map_one]
    ring
  have hsr : ∀ a b b' : Fin n → ℂ, hJ ε a (b - b') = hJ ε a b - hJ ε a b' := by
    intro a b b'
    rw [sub_eq_add_neg, ← neg_one_smul ℂ b', hJ_add_r, hJ_smul_r]
    ring
  have h1 : hJ ε x (∑ b, (ξ b * hJ ε (u b) y) • u b) =
      ∑ b, (ξ b * hJ ε (u b) y) * conj (hJ ε (u b) x) := by
    rw [hJ_fsum_r]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hJ_cj ε x (u b)]
  have h2 : hJ ε (∑ a, (ξ a * hJ ε (u a) x) • u a) y =
      ∑ a, conj (ξ a * hJ ε (u a) x) * hJ ε (u a) y := hJ_fsum_l ε _ _ _
  have h12 : hJ ε (∑ a, (ξ a * hJ ε (u a) x) • u a) (∑ b, (ξ b * hJ ε (u b) y) • u b) =
      ∑ a, conj (ξ a * hJ ε (u a) x) * ((ξ a * hJ ε (u a) y) * hJ ε (u a) (u a)) := by
    rw [hJ_fsum_l]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hJ_fsum_r, Finset.sum_eq_single a]
    · intro b _ hb
      rw [horth a b (Ne.symm hb), mul_zero]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  rw [tvm_apply, tvm_apply, hsl, hsr, hsr, h1, h2, h12]
  have hz : ∑ b, (ξ b * hJ ε (u b) y) * conj (hJ ε (u b) x) +
      ∑ a, conj (ξ a * hJ ε (u a) x) * hJ ε (u a) y -
      ∑ a, conj (ξ a * hJ ε (u a) x) * ((ξ a * hJ ε (u a) y) * hJ ε (u a) (u a)) = 0 := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_eq_zero fun b _ => ?_
    rw [map_mul]
    linear_combination (conj (hJ ε (u b) x) * hJ ε (u b) y) * hξ b
  linear_combination -hz
end Formalism.L2.SG.RealObj.InfCut.ProductExactness
