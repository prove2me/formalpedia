-- Prove2me | solution 1 for KKP.witnessPlane_orthonormal
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-12-01T12:01:13.116169+00:00
-- url     : https://prove2.me/submissions/88caaee3-cee2-49f3-93c1-e0617162d117

module
public import Definitions.hex_66.hex_84.Def_KKP_Witness
public import Definitions.hex_32.hex_c1.Def_KKP_Compression
public import Definitions.hex_ce.hex_53.Def_KKP_Certificate
public import Definitions.hex_1e.hex_bd.Def_KKP_SpectralWitness
public import Theorems.hex_57.hex_96.Thm_KKP_normalizeVector_norm
public import Theorems.hex_6c.hex_48.Thm_CounterexampleCertificate_denominator_pos
public import Theorems.hex_e1.hex_61.Thm_KKPSpectral_BN_posPart_apply
public import Theorems.hex_62.hex_9d.Thm_KKP_witnessU_norm
public import Theorems.hex_9b.hex_95.Thm_KKP_witnessV_norm
public import Theorems.hex_c9.hex_ac.Thm_KKP_witnesses_orthogonal
attribute [local simp] KKPSpectral.BN.posPart_apply



set_option autoImplicit true
@[expose] public section
public section
open KKP
open Matrix
namespace KKP
theorem _root_.solution (s : ℕ) (hs : 3 ≤ s) :
    (witnessPlane s)ᵀ * witnessPlane s = 1 := by
  have hs0 : 0 < s := by omega
  have hr : (3 : ℝ) ≤ s := by exact_mod_cast hs
  have hu : 0 < witnessU s ⬝ᵥ witnessU s := by rw [witnessU_norm]; positivity
  have hv : 0 < witnessV s ⬝ᵥ witnessV s := by
    rw [witnessV_norm s hs0]
    exact mul_pos (by exact_mod_cast hs0) (CounterexampleCertificate.denominator_pos _ hr)
  have huv : normalizeVector (witnessU s) ⬝ᵥ normalizeVector (witnessV s) = 0 := by
    simp [normalizeVector, smul_dotProduct, dotProduct_smul, witnesses_orthogonal s hs0]
  ext i j
  fin_cases i <;> fin_cases j
  · change normalizeVector (witnessU s) ⬝ᵥ normalizeVector (witnessU s) = 1
    exact normalizeVector_norm _ hu
  · change normalizeVector (witnessU s) ⬝ᵥ normalizeVector (witnessV s) = 0
    exact huv
  · change normalizeVector (witnessV s) ⬝ᵥ normalizeVector (witnessU s) = 0
    rwa [dotProduct_comm]
  · change normalizeVector (witnessV s) ⬝ᵥ normalizeVector (witnessV s) = 1
    exact normalizeVector_norm _ hv
end KKP
