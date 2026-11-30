-- Prove2me | solution 1 for PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials.herm_of_unit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T16:35:35.728616+00:00
-- url     : https://prove2.me/submissions/dcaead82-1ee7-4684-b686-83e189d4a9a0

import Definitions.hex_f7.hex_4b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_MatDefs
import Definitions.hex_96.hex_8e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_LiteratureResults_KTheoryStability_ReductionBoundsTorsion_PermutationSigns_PlacePermOperatorCommutantSpan
import Theorems.hex_e5.hex_39.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_grid
import Theorems.hex_5d.hex_7a.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_blk_smul
import Theorems.hex_d2.hex_26.Thm_PositivityTheory_KB_BlockInvariants_WeightTwoPolynomials_blk_sum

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
open PositivityTheory PositivityTheory.KB PositivityTheory.KB.BlockInvariants
open PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
variable {W : Type} [Fintype W] [DecidableEq W] {m q : ℕ}
namespace PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
theorem _root_.solution (φ : Matrix (Fin q → Ix W m) (Fin q → Ix W m) ℂ →ₗ[ℂ] ℂ)
    (hU : ∀ d : W → Matrix (Fin m) (Fin m) ℂ, (∀ w, d w ∈ unitaryGroup (Fin m) ℂ) → φ (tp q (blk d)) = 0)
    (d : W → Matrix (Fin m) (Fin m) ℂ) (hd : ∀ w, (d w).IsHermitian) : φ (tp q (blk d)) = 0 := by
  set v : W → Matrix (Fin m) (Fin m) ℂ := fun w => ((hd w).eigenvectorUnitary : Matrix (Fin m) (Fin m) ℂ)
  have hv : ∀ w, v w ∈ unitaryGroup (Fin m) ℂ := fun w => ((hd w).eigenvectorUnitary).2
  let M : Ix W m → Matrix (Ix W m) (Ix W m) ℂ := fun k =>
    blk fun w => if w = k.1 then v w * diagonal (Pi.single k.2 1) * star (v w) else 0
  have hsum : ∀ c : Ix W m → ℂ, ∑ k, c k • M k =
      blk fun w => v w * diagonal (fun a => c (w, a)) * star (v w) := by
    intro c
    simp_rw [M, ← blk_smul, ← blk_sum]
    congr 1
    funext w
    rw [Finset.sum_apply, Fintype.sum_prod_type, Finset.sum_eq_single w]
    · simp only [Pi.smul_apply, if_true]
      have hd1 : ∑ x : Fin m, c (w, x) • diagonal (Pi.single x (1 : ℂ)) = diagonal fun a => c (w, a) := by
        ext i j
        simp only [Matrix.sum_apply, Matrix.smul_apply, diagonal_apply, smul_eq_mul]
        split_ifs with h
        · subst h; simp [Pi.single_apply]
        · simp
      rw [← hd1, Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Matrix.mul_smul, Matrix.smul_mul]
    · intro w' _ hw'
      simp [Ne.symm hw']
    · simp
  have hcirc : ∀ c : Ix W m → ℂ, (∀ k, ‖c k‖ = 1) → φ (tp q (∑ k, c k • M k)) = 0 := by
    intro c hc
    rw [hsum]
    refine hU _ fun w => ?_
    refine Submonoid.mul_mem _ (Submonoid.mul_mem _ (hv w) ?_) (Unitary.star_mem (hv w))
    rw [mem_unitaryGroup_iff, star_eq_conjTranspose, diagonal_conjTranspose, diagonal_mul_diagonal,
      ← diagonal_one]
    congr 1
    funext a
    simp only [Pi.star_apply]
    rw [Complex.star_def, Complex.mul_conj', hc (w, a)]
    simp
  have hq : 0 < q + 1 := Nat.succ_pos q
  have hζ := Complex.isPrimitiveRoot_exp (q + 1) (Nat.succ_ne_zero q)
  have hall := grid φ M (fun _ => Polynomial.nthRootsFinset (q + 1) (1 : ℂ))
    (fun _ => by rw [hζ.card_nthRootsFinset]; omega)
    (fun c hc => hcirc c fun k => Complex.norm_eq_one_of_pow_eq_one
      ((Polynomial.mem_nthRootsFinset hq (1 : ℂ)).1 (hc k)) (Nat.succ_ne_zero q))
  have := hall fun k => ((hd k.1).eigenvalues k.2 : ℂ)
  rw [hsum] at this
  have e : d = fun w => v w * diagonal (fun a => ((hd w).eigenvalues a : ℂ)) * star (v w) := by
    funext w
    conv_lhs => rw [(hd w).spectral_theorem]
    rfl
  rw [e]
  exact this
end PositivityTheory.KB.BlockInvariants.WeightTwoPolynomials
