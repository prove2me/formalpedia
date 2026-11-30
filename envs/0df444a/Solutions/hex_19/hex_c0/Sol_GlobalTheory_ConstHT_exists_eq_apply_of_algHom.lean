-- Prove2me | solution 1 for GlobalTheory.ConstHT.exists_eq_apply_of_algHom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T13:39:35.914081+00:00
-- url     : https://prove2.me/submissions/e8c386e6-a7d3-4e2a-8005-33f18d5b6dfa

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_dd.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConvEqOneOfForallPairing
import Definitions.hex_a3.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConstantPDivGroupOmegaTrivialHodgeTateBasis
import Theorems.hex_2d.hex_14.Thm_GlobalTheory_AugCot_baseChangeAug_tmul
import Theorems.hex_c3.hex_22.Thm_GlobalTheory_AugCot_baseChangeEquiv_tmul_d
import Theorems.hex_7d.hex_50.Thm_GlobalTheory_AugCot_mvPolynomialBasis_apply
import Theorems.hex_94.hex_66.Thm_GlobalTheory_PDivGroup_muLieGen_dlogT
import Theorems.hex_db.hex_61.Thm_GlobalTheory_PDivGroup_tateLevel_apply
import Theorems.hex_24.hex_51.Thm_GlobalTheory_PDiv_digit_zero
import Theorems.hex_af.hex_03.Thm_GlobalTheory_PDiv_muChar_muT
import Theorems.hex_4a.hex_3d.Thm_ReciprocityTheory_PGsh_IsPtDer_map_one
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.AugCot.baseChangeAug_tmul
attribute [local simp] GlobalTheory.AugCot.baseChangeEquiv_tmul_d
attribute [local simp] GlobalTheory.AugCot.mvPolynomialBasis_apply
attribute [local simp] GlobalTheory.PDiv.digit_zero
attribute [local simp] GlobalTheory.PDiv.muChar_muT
attribute [local simp] GlobalTheory.PDivGroup.muLieGen_dlogT
attribute [local simp] GlobalTheory.PDivGroup.tateLevel_apply



set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup Coalgebra Bialgebra WithConv
open GlobalTheory GlobalTheory.ConstHT
namespace GlobalTheory.ConstHT
theorem _root_.solution {O : Type} [CommRing O] [IsDomain O] {N : ℕ}
    (f : (Fin N → O) →ₐ[O] O) : ∃ k, ∀ v, f v = v k := by
  have hsq : ∀ k, (Pi.single k (1 : O) : Fin N → O) * Pi.single k 1 = Pi.single k 1 := fun k => by
    ext j; by_cases hj : j = k <;> simp [Pi.single_apply, hj]
  have hid : ∀ k, f (Pi.single k 1) = 0 ∨ f (Pi.single k 1) = 1 := fun k =>
    IsIdempotentElem.iff_eq_zero_or_one.1 (by
      change f _ * f _ = f _
      rw [← map_mul, hsq])
  have hsum : ∑ k, f (Pi.single k 1) = 1 := by
    rw [← map_sum, ← map_one f]
    congr 1
    ext j
    simp [Finset.sum_apply, Pi.single_apply]
  obtain ⟨k, hk⟩ : ∃ k, f (Pi.single k 1) = 1 := by
    by_contra hne
    push_neg at hne
    have h0 : ∑ k, f (Pi.single k 1) = 0 :=
      Finset.sum_eq_zero fun k _ => (hid k).resolve_right (hne k)
    exact zero_ne_one (h0.symm.trans hsum)
  refine ⟨k, fun v => ?_⟩
  have h1 : v * Pi.single k 1 = (v k) • (Pi.single k 1 : Fin N → O) := by
    ext j; by_cases hj : j = k <;> simp [Pi.single_apply, hj]
  calc f v = f v * f (Pi.single k 1) := by rw [hk, mul_one]
    _ = v k := by rw [← map_mul, h1, map_smul, hk, smul_eq_mul, mul_one]
end GlobalTheory.ConstHT
