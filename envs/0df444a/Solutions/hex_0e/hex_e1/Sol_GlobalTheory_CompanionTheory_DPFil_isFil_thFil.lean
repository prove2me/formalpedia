-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.DPFil.isFil_thFil
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T19:42:37.19946+00:00
-- url     : https://prove2.me/submissions/7656d504-0638-46db-b91b-cf6fbd6d4bfb

import Mathlib
import Definitions.hex_82.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SheafFiltrationProperty
import Definitions.hex_e5.hex_dc.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ThickeningFiltrationIsFil
import Theorems.hex_c7.hex_23.Thm_GlobalTheory_CompanionTheory_DPFil_dividedPowerFiltration_mul_le
import Theorems.hex_8e.hex_c6.Thm_GlobalTheory_CompanionTheory_DPFil_dividedPowerFiltration_one_le
import Theorems.hex_e1.hex_46.Thm_GlobalTheory_CompanionTheory_DPFil_dpow_mem_pdP
import Theorems.hex_16.hex_8f.Thm_GlobalTheory_LogCris_Thick_J_le_pdPow_one
import Theorems.hex_ea.hex_26.Thm_GlobalTheory_LogCris_Thick_pdPow_anti
import Theorems.hex_94.hex_cb.Thm_GlobalTheory_LogCris_Thick_pdPow_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry GlobalTheory.LogCris CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.DPFil
namespace GlobalTheory.CompanionTheory.DPFil
theorem _root_.solution : ∀ {b : Base} (L : b.Fun), IsFil (thP L) (thFil L) := by
  intro b L
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro r hr T
    change T.pdPow r.toNat = ⊤
    rw [Int.toNat_of_nonpos hr]
    exact T.pdPow_zero
  · intro T
    change T.pdPow (1 : ℤ).toNat = T.J
    exact le_antisymm (dividedPowerFiltration_one_le T.δ) T.J_le_pdPow_one
  · intro r r' h T
    exact T.pdPow_anti (Int.toNat_le_toNat h)
  · intro r r' T x y hx hy
    have hx' : (show T.B from x) ∈ pdP T.δ r := by
      have : (show T.B from x) ∈ T.pdPow ((r : ℤ).toNat) := hx
      rw [Int.toNat_natCast] at this
      exact this
    have hy' : (show T.B from y) ∈ pdP T.δ r' := by
      have : (show T.B from y) ∈ T.pdPow ((r' : ℤ).toNat) := hy
      rw [Int.toNat_natCast] at this
      exact this
    have h := dividedPowerFiltration_mul_le T.δ r r' (Ideal.mul_mem_mul hx' hy')
    change _ ∈ T.pdPow (((r + r' : ℕ) : ℤ).toNat)
    rw [Int.toNat_natCast]
    exact h
  · intro k T x hx
    change _ ∈ T.pdPow ((k : ℤ).toNat)
    rw [Int.toNat_natCast]
    exact dpow_mem_pdP T.δ k hx
end GlobalTheory.CompanionTheory.DPFil
