-- Prove2me | solution 1 for GlobalTheory.TensorDecomp.eq_cyc_of_min
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T14:57:39.614485+00:00
-- url     : https://prove2.me/submissions/d55b0588-f45c-4495-bbdb-a4be96d86670

import Mathlib
import Definitions.hex_5a.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_PiTensorSubmoduleEqTopOfAbsolutelyIrreducibleSta
import Definitions.hex_fd.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsTensorDecompositionCommutingFamilies
import Theorems.hex_ad.hex_13.Thm_GlobalTheory_TensorDecomp_cyc_le
import Theorems.hex_21.hex_d4.Thm_GlobalTheory_TensorDecomp_cyc_apply_le
import Theorems.hex_e1.hex_30.Thm_Formalism_L2_Pj_IsCoreIso_trans
import Theorems.hex_bd.hex_01.Thm_GlobalTheory_IsSaturatedSubmodule_eq_of_le_of_finrank_eq
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TensorDecomp
open GlobalTheory.Chain.IoLift Module
variable {ι : Type} {W : Type} [AddCommGroup W] [Module ℂ W] {G : ι → Type}
  (a : ∀ i, G i → Module.End ℂ W)
variable {a}
namespace GlobalTheory.TensorDecomp
theorem _root_.solution [Fintype ι] [FiniteDimensional ℂ W]
    (hc : ∀ i j, i ≠ j → ∀ g h, a i g * a j h = a j h * a i g) {w₀ : W}
    (hmin : ∀ w : W, w ≠ 0 → ∑ i, finrank ℂ (cyc a i w₀) ≤ ∑ i, finrank ℂ (cyc a i w))
    (i : ι) (N : Submodule ℂ W) (hle : N ≤ cyc a i w₀) (hN : ∀ g, ∀ x ∈ N, a i g x ∈ N) (hne : N ≠ ⊥) :
    N = cyc a i w₀ := by
  classical
  obtain ⟨w, hwN, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨α, hα, hαw⟩ := mem_cyc.1 (hle hwN)
  have h1 : cyc a i w ≤ N := cyc_le N hN hwN
  have hle' : ∀ j ∈ (Finset.univ : Finset ι), finrank ℂ (cyc a j w) ≤ finrank ℂ (cyc a j w₀) := by
    intro j _
    by_cases hij : i = j
    · subst hij
      exact Submodule.finrank_mono (h1.trans hle)
    · rw [← hαw]
      exact (Submodule.finrank_mono (cyc_apply_le hc hij hα w₀)).trans (Submodule.finrank_map_le _ _)
  have heq := (Finset.sum_eq_sum_iff_of_le hle').1 (le_antisymm (Finset.sum_le_sum hle') (hmin w hw0))
  have hi := Submodule.eq_of_le_of_finrank_eq (h1.trans hle) (heq i (Finset.mem_univ i))
  exact le_antisymm hle (hi ▸ h1)
end GlobalTheory.TensorDecomp
