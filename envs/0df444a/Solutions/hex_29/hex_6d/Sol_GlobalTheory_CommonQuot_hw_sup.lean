-- Prove2me | solution 1 for GlobalTheory.CommonQuot.hw_sup
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T18:04:19.220683+00:00
-- url     : https://prove2.me/submissions/558c86ba-25cc-4cf2-9fb8-02017f4cbad7

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_cf.hex_00.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DiscreteSeriesHermitianUnique
import Definitions.hex_06.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GlBlockFiniteDimModuleStructure
import Definitions.hex_19.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCommonIrreducibleQuotient
import Theorems.hex_f0.hex_46.Thm_GlobalTheory_CommonQuot_split_hw
import Theorems.hex_94.hex_0b.Thm_GlobalTheory_BlockReps_exists_compl
import Theorems.hex_fb.hex_e9.Thm_GlobalTheory_BlockReps_stable_inf


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible
open GlobalTheory.FockAlg (genSub)
noncomputable section
open GlobalTheory GlobalTheory.CommonQuot
variable {p q : ℕ}
variable {V V' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
namespace GlobalTheory.CommonQuot
theorem _root_.solution {a : Mat p q →ₗ[ℂ] Module.End ℂ V} (hL : IsKLieAct a)
    (hwts : ∀ v, v ∈ ⨆ μ : Ix p q → ℚ, wtSub a μ) {μ : Ix p q → ℚ} {U W : Submodule ℂ V}
    [FiniteDimensional ℂ W] (sU : KStable a U) (sW : KStable a W) {v : V} (hv : v ∈ U ⊔ W)
    (h : v ∈ hwSub a μ) : ∃ y ∈ U, ∃ z ∈ W, y ∈ hwSub a μ ∧ z ∈ hwSub a μ ∧ y + z = v := by
  obtain ⟨C, sC, hUC, hUCW⟩ := GlobalTheory.BlockReps.exists_compl hL sW (fun v _ => hwts v) (U ⊓ W)
    inf_le_right (GlobalTheory.BlockReps.stable_inf sU sW)
  have hCW : C ≤ W := by rw [← hUCW]; exact le_sup_right
  have hdisj : U ⊓ C = ⊥ := by
    rw [eq_bot_iff]; rintro x ⟨hxU, hxC⟩
    have : x ∈ (U ⊓ W) ⊓ C := ⟨⟨hxU, hCW hxC⟩, hxC⟩
    rwa [hUC] at this
  obtain ⟨u, hu, w, hw, rfl⟩ := Submodule.mem_sup.1 hv
  have hw' : w ∈ (U ⊓ W) ⊔ C := by rw [hUCW]; exact hw
  obtain ⟨w1, hw1, c, hc, rfl⟩ := Submodule.mem_sup.1 hw'
  have hsum : (u + w1) + c = u + (w1 + c) := add_assoc _ _ _
  rw [← hsum] at h
  obtain ⟨h1, h2⟩ := split_hw sU sC hdisj (U.add_mem hu hw1.1) hc h
  exact ⟨u + w1, U.add_mem hu hw1.1, c, hCW hc, h1, h2, hsum⟩
end GlobalTheory.CommonQuot
