-- Prove2me | solution 1 for GlobalTheory.PrinTwo.coord_isLC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-27T12:05:10.73396+00:00
-- url     : https://prove2.me/submissions/db56f1fe-fb5a-4f2a-8ffa-672cbc61b78a

import Mathlib
import Definitions.hex_76.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WEMulNUMulTD
import Definitions.hex_10.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrincipalSeriesCoordinateLocallyConstant
import Theorems.hex_b3.hex_3d.Thm_GlobalTheory_PrinTwo_nU_zero
import Theorems.hex_c7.hex_b7.Thm_GlobalTheory_PrinTwo_continuous_nU
import Theorems.hex_07.hex_c2.Thm_GlobalTheory_PrinTwo_exists_unit_ball_subset
import Theorems.hex_07.hex_9d.Thm_GlobalTheory_PrinTwo_bchar_one
import Theorems.hex_20.hex_34.Thm_GlobalTheory_PrinTwo_coordL_apply
import Theorems.hex_a8.hex_07.Thm_GlobalTheory_PrinTwo_evL_apply
import Theorems.hex_1b.hex_62.Thm_GlobalTheory_PrinTwo_nU_mul_nU
import Theorems.hex_0a.hex_ac.Thm_GlobalTheory_PrinTwo_val_bor
import Theorems.hex_80.hex_73.Thm_GlobalTheory_PrinTwo_val_nL
import Theorems.hex_60.hex_9b.Thm_GlobalTheory_PrinTwo_val_nU
import Theorems.hex_56.hex_f5.Thm_GlobalTheory_PrinTwo_val_tD
import Theorems.hex_45.hex_7c.Thm_GlobalTheory_PrinTwo_val_wE
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.PrinTwo.bchar_one
attribute [local simp] GlobalTheory.PrinTwo.coordL_apply
attribute [local simp] GlobalTheory.PrinTwo.evL_apply
attribute [local simp] GlobalTheory.PrinTwo.val_bor
attribute [local simp] GlobalTheory.PrinTwo.val_nL
attribute [local simp] GlobalTheory.PrinTwo.val_nU
attribute [local simp] GlobalTheory.PrinTwo.val_tD
attribute [local simp] GlobalTheory.PrinTwo.val_wE



set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix Topology
open GlobalTheory GlobalTheory.PrinTwo
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
namespace GlobalTheory.PrinTwo
theorem _root_.solution : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (μ₁ μ₂ : kˣ →* ℂˣ) (f : GlobalTheory.PrinTwo.PSp μ₁ μ₂), GlobalTheory.PrinTwo.IsLC (GlobalTheory.PrinTwo.coord f) := by
  intro k _ _ _ _ μ₁ μ₂ f
  have hO : IsOpen (_ : Set (GL (Fin (1 + 1)) k)) := f.2
  have hmem := (continuous_nU (k := k)).continuousAt.preimage_mem_nhds (x := 0)
    (by rw [nU_zero]; exact hO.mem_nhds (by show _ = _; rw [map_one]; rfl))
  obtain ⟨r, hr⟩ := exists_unit_ball_subset hmem
  refine ⟨r, fun x y hy => ?_⟩
  have hfix := hr hy
  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hfix
  have h2 := congrArg (fun F => TensorProduct.lid ℂ ℂ (F.1 (wE * nU x))) hfix
  simp only [coord, ev, ← nU_mul_nU, ← mul_assoc]
  exact h2
end GlobalTheory.PrinTwo
