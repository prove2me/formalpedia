-- Prove2me | solution 1 for GlobalTheory.LatSplitPrime.not_forall_pos
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-27T11:09:13.759291+00:00
-- url     : https://prove2.me/submissions/4db3803f-0efc-4293-9cee-29864df7f245

import Mathlib
import Definitions.hex_54.hex_0d.Def_Development_AbelianVarietyTheory_Definitions_ExistenceOfLattices_PermutesRefl
import Definitions.hex_da.hex_a3.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnFree
import Definitions.hex_bf.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HermitianFormsSameSignatureSameSpace
import Definitions.hex_4b.hex_13.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SignatureHermitianModelOfDatum
import Definitions.hex_fd.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLatticeSplitIndexPrimeTo
import Theorems.hex_47.hex_f9.Thm_GlobalTheory_LatSplitPrime_sum_orth
import Theorems.hex_0b.hex_1c.Thm_GlobalTheory_LatSplitPrime_map_herm
import Theorems.hex_de.hex_2d.Thm_GlobalTheory_LatSplitPrime_re_comb
import Theorems.hex_66.hex_83.Thm_GlobalTheory_LatSplitPrime_exists_ker
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.HermModel
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.LatSplitPrime
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}
namespace GlobalTheory.LatSplitPrime
theorem _root_.solution : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r p : ℕ) (G : Matrix (Fin r) (Fin r) E) (τ : E →+* ℂ) (Q : Matrix (Fin r) (Fin r) ℂ), Q.det ≠ 0 → (FD.gram τ G Q = Matrix.diagonal fun a : Fin r => ((FD.sgn p (a : ℕ) : ℝ) : ℂ)) → ∀ v : Fin (p + 1) → Fin r → E, (∀ i j, i ≠ j → FD.herm G (v i) (v j) = 0) → ¬ ∀ i, 0 < (τ (FD.herm G (v i) (v i))).re := by
  intro E _ _ _ r p G τ Q hdet hQ v ho hpos
  let res : (Fin r → ℂ) →ₗ[ℂ] (Fin p → ℂ) :=
    LinearMap.pi fun a => if h : (a : ℕ) < r then LinearMap.proj (⟨a, h⟩ : Fin r) else 0
  obtain ⟨c, hc, h0⟩ := exists_ker (Nat.lt_succ_self p)
    (res ∘ₗ Matrix.mulVecLin Q⁻¹ ∘ₗ Fintype.linearCombination ℂ fun i => τ ∘ v i)
  have h1 := sum_orth (sesqC τ G) c (fun i => τ ∘ v i) fun i j hij =>
    (map_herm τ G _ _).symm.trans (by rw [ho i j hij, map_zero])
  change res (Q⁻¹ *ᵥ ∑ i, c i • (τ ∘ v i)) = 0 at h0
  generalize ∑ i, c i • (τ ∘ v i) = x at h0 h1
  have h2 := re_comb τ G hQ (Q⁻¹ *ᵥ x)
  rw [mulVec_mulVec, mul_nonsing_inv _ (isUnit_iff_ne_zero.2 hdet), one_mulVec] at h2
  have h3 : (FD.hermC τ G x x).re ≤ 0 := by
    rw [h2]
    refine Finset.sum_nonpos fun a _ => ?_
    by_cases h : (a : ℕ) < p
    · have := congrFun h0 ⟨a, h⟩
      simp only [res, LinearMap.pi_apply, a.2, dif_pos, LinearMap.proj_apply, Pi.zero_apply] at this
      rw [this]
      simp
    · simp [FD.sgn, h, Complex.normSq_nonneg]
  have h4 : 0 < (sesqC τ G x x).re := by
    rw [h1, Complex.re_sum]
    obtain ⟨j, hj⟩ := Function.ne_iff.1 hc
    have e : ∀ i, (c i * starRingEnd ℂ (c i) * sesqC τ G (τ ∘ v i) (τ ∘ v i)).re =
        Complex.normSq (c i) * (τ (FD.herm G (v i) (v i))).re := fun i => by
      rw [Complex.mul_conj, Complex.re_ofReal_mul, map_herm]
      rfl
    refine Finset.sum_pos' (fun i _ => ?_) ⟨j, Finset.mem_univ _, ?_⟩
    · rw [e]
      exact mul_nonneg (Complex.normSq_nonneg _) (hpos i).le
    · rw [e]
      exact mul_pos (Complex.normSq_pos.2 hj) (hpos j)
  exact absurd h4 (not_lt.2 h3)
end GlobalTheory.LatSplitPrime
