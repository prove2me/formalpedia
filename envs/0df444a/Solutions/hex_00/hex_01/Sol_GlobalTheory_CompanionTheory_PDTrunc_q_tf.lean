-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.PDTrunc.q_tf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T11:07:08.821293+00:00
-- url     : https://prove2.me/submissions/8826e7b0-0cb1-4ec3-82d9-9873010d8009

import Mathlib
import Definitions.hex_4a.hex_65.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_InclStd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ee.hex_ed.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_FilIsSubDPIdeal
import Definitions.hex_64.hex_13.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FilteredCohomologyRestrictionBijective
import Theorems.hex_76.hex_b0.Thm_GlobalTheory_CompanionTheory_PDTrunc_pdPow_q
import Theorems.hex_65.hex_ef.Thm_GlobalTheory_CompanionTheory_PDTrunc_mem_of_mk
import Theorems.hex_ad.hex_b1.Thm_GlobalTheory_CatCoh_H1_mk_surjective
import Theorems.hex_4f.hex_f3.Thm_GlobalTheory_CatCoh_H2_mk_surjective
import Theorems.hex_ea.hex_26.Thm_GlobalTheory_LogCris_Thick_pdPow_anti
import Theorems.hex_89.hex_89.Thm_GlobalTheory_Serre_IsTensor_ofRetract_tmul
import Theorems.hex_d9.hex_ea.Thm_GlobalTheory_Serre_Lie_map_mul
import Theorems.hex_e4.hex_f5.Thm_GlobalTheory_Serre_mulChar_tmul
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.Serre.IsTensor.ofRetract_tmul
attribute [local simp] GlobalTheory.Serre.mulChar_tmul



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory AlgebraicGeometry TensorProduct GlobalTheory.LogCris DividedPowers CrystallineSemistableComparison CrystallineSemistableComparison.Pb
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PDTrunc
variable {O R : Type} [CommRing O] [CommRing R] {I : Ideal R} {γ : DividedPowers I} {X : Scheme.{0}}
  {q : X ⟶ Spec (CommRingCat.of O)} {κ : O →+* R ⧸ I} {Q Q' : ObjectProperty (Thick (nlFun γ 0 X q κ))}
namespace GlobalTheory.CompanionTheory.PDTrunc
theorem _root_.solution (T : Thick (nlFun γ 0 X q κ)) {l s : ℕ} (hs : 1 ≤ s)
    (h : l = 1 ∨ ∀ (r : ℕ) (x : T.B), (l : T.B) * x ∈ T.pdPow r → x ∈ T.pdPow r) (r : ℕ) (x : (qT T hs).B)
    (hx : (l : (qT T hs).B) * x ∈ (qT T hs).pdPow r) : x ∈ (qT T hs).pdPow r := by
  rcases h with rfl | h
  · simpa using hx
  obtain ⟨y, rfl⟩ := Ideal.Quotient.mk_surjective x
  have h1 : Ideal.Quotient.mk (T.pdPow s) ((l : T.B) * y) ∈ (qT T hs).pdPow (min r s) := by
    refine (qT T hs).pdPow_anti (min_le_left r s) ?_
    rw [map_mul, map_natCast]
    exact hx
  have h2 := h _ _ (mem_of_mk T hs (min_le_right r s) h1)
  rw [pdPow_q]
  rcases le_total r s with hrs | hrs
  · rw [min_eq_left hrs] at h2
    exact Ideal.mem_map_of_mem _ h2
  · rw [min_eq_right hrs] at h2
    rw [Ideal.Quotient.eq_zero_iff_mem.2 h2]
    exact Ideal.zero_mem _
end GlobalTheory.CompanionTheory.PDTrunc
