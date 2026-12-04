-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.OneSurjC.dh_bd
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-03T14:42:55.950477+00:00
-- url     : https://prove2.me/submissions/e0176ab1-1fac-49cb-a175-4f3f5db3acba

import Mathlib
import Definitions.hex_5c.hex_75.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_HodgeSurjectivity_CosieveRes
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_27.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SglMem
import Theorems.hex_bb.hex_8d.Thm_GlobalTheory_CompanionTheory_OneSurjC_Pv_zero
import Theorems.hex_4b.hex_60.Thm_GlobalTheory_CompanionTheory_OneSurjC_Vn_zero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CrystallineSemistableComparison CrystallineSemistableComparison.Onto
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OneSurjC
universe w w'
variable {R : Type} [CommRing R]
variable {K : DCx.{w} R}
namespace GlobalTheory.CompanionTheory.OneSurjC
theorem _root_.solution {y : ∀ p q, K.X p q} (hD : K.D y = 0) (p a : ℕ) : K.dh p a (y p a) ∈ (K.col (p + 1)).B a := by
  cases a with
  | zero =>
    have h := congrFun (congrFun hD (p + 1)) 0
    rw [K.D_apply] at h
    have h0 : K.Dv y (p + 1) 0 = 0 := rfl
    rw [h0, smul_zero, add_zero] at h
    exact h
  | succ a =>
    have h := congrFun (congrFun hD (p + 1)) (a + 1)
    rw [K.D_apply] at h
    have h' : K.dh p (a + 1) (y p (a + 1)) + (-1 : ℤ) ^ (p + 1) • K.dv (p + 1) a (y (p + 1) a) = 0 := h
    refine ⟨-((-1 : ℤ) ^ (p + 1) • y (p + 1) a), ?_⟩
    change K.dv (p + 1) a (-((-1 : ℤ) ^ (p + 1) • y (p + 1) a)) = _
    rw [map_neg, map_zsmul]
    exact (eq_neg_of_add_eq_zero_left h').symm
end GlobalTheory.CompanionTheory.OneSurjC
