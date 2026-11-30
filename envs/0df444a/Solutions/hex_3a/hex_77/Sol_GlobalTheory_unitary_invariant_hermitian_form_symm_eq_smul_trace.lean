-- Prove2me | solution 1 for GlobalTheory.unitary_invariant_hermitian_form_symm_eq_smul_trace
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T02:21:44.14503+00:00
-- url     : https://prove2.me/submissions/f60bc682-2551-4d16-b819-c412facc0347

import Mathlib
import Definitions.hex_ca.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryInvariantHermitianFormSymmEqSmulTrace
import Theorems.hex_35.hex_02.Thm_GlobalTheory_SymSqForm_Good_zero_left
import Theorems.hex_0f.hex_92.Thm_GlobalTheory_SymSqForm_Good_diag_eq
import Theorems.hex_a9.hex_65.Thm_GlobalTheory_SymSqForm_Good_vanish
import Theorems.hex_18.hex_e8.Thm_GlobalTheory_SymSqForm_good_trace

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open GlobalTheory
open SymSqForm
namespace GlobalTheory
theorem _root_.solution :
    ∀ (g : ℕ) (h : Matrix (Fin g) (Fin g) ℂ → Matrix (Fin g) (Fin g) ℂ → ℂ),
      (∀ (a : ℂ) Z Z' W, h (a • Z + Z') W = a * h Z W + h Z' W) →
      (∀ Z W, h W Z = star (h Z W)) →
      (∀ (k : Matrix.unitaryGroup (Fin g) ℂ) Z W, Z.IsSymm → W.IsSymm →
        h (k.1 * Z * k.1ᵀ) (k.1 * W * k.1ᵀ) = h Z W) →
      ∃ c : ℝ, ∀ Z W, Z.IsSymm → W.IsSymm → h Z W = c * (Z * Wᴴ).trace := by
  intro g h H1 H2 H3
  have hf : Good h := ⟨H1, H2, H3⟩
  cases g with
  | zero =>
    refine ⟨0, fun Z W _ _ => ?_⟩
    have hZ : Z = 0 := Subsingleton.elim _ _
    rw [hZ, hf.zero_left]; simp
  | succ m =>
    have hs := good_trace (n := m + 1)
    set S : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := Q (e 0) (e 0) with hS
    set h0 := h S S with hh0
    set s0 := (S * Sᴴ).trace with hs0
    have h0r : star h0 = h0 := (H2 S S).symm
    have s0r : star s0 = s0 := (hs.2.1 S S).symm
    have s0ne : s0 ≠ 0 := by
      rw [hs0, hS]
      simp [Q, e, Matrix.trace, Matrix.mul_apply, vecMulVec_apply, Pi.single_apply, Fin.sum_univ_succ,
        Fin.succ_ne_zero]
    have hg : Good (fun Z W => h Z W * s0 - (Z * Wᴴ).trace * h0) := by
      refine ⟨fun a Z Z' W => ?_, fun Z W => ?_, fun k Z W hZ hW => ?_⟩
      · have := hs.1 a Z Z' W
        simp only at this ⊢
        rw [H1, this]; ring
      · simp only [star_sub, star_mul', h0r, s0r]
        rw [H2 Z W, show (W * Zᴴ).trace = star ((Z * Wᴴ).trace) from hs.2.1 Z W]
      · have := hs.2.2 k Z W hZ hW
        simp only at this ⊢
        rw [H3 k Z W hZ hW, this]
    have hz : ∀ a, (fun Z W => h Z W * s0 - (Z * Wᴴ).trace * h0) (Q (e a) (e a)) (Q (e a) (e a)) = 0 := by
      intro a
      have := hg.diag_eq a 0
      simp only at this ⊢
      rw [this, ← hS, ← hh0, ← hs0]
      ring
    have hreal : (((h0 / s0).re : ℝ) : ℂ) = h0 / s0 := by
      apply Complex.conj_eq_iff_re.mp
      rw [map_div₀]
      exact congrArg₂ (· / ·) h0r s0r
    refine ⟨(h0 / s0).re, fun Z W hZ hW => ?_⟩
    have := hg.vanish hz Z W hZ hW
    rw [hreal]
    field_simp
    linear_combination this
end GlobalTheory
