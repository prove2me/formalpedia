-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_proof_cd6eb11599d2
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-02T16:03:21.59765+00:00
-- url     : https://prove2.me/submissions/7edf4a11-5148-4d9c-8b9e-f66a3f86a28d

import Mathlib
import Definitions.hex_48.hex_f8.Def_GroundTheory_HeightsAndTheta_Heights_DiscreteValuationNumbers_Cartier
import Definitions.hex_d3.hex_e3.Def_GroundTheory_HeightsAndTheta_Heights_HeightComparison_IsMultiHomogIdealIff
import Definitions.hex_b9.hex_53.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PChangeOfModel
import Definitions.hex_d6.hex_5a.Def_GroundTheory_HeightsAndTheta_Heights_HilbertSamuel_PGraphIsometric
import Theorems.hex_ad.hex_46.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_divCycle_eq_of_local_4c1557f3b5d9
import Theorems.hex_66.hex_1f.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_graphMap_rename_inlV_833d0140fb95
import Theorems.hex_a3.hex_1a.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_minor_mem_663e0dfb408f
import Theorems.hex_66.hex_b3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_isMultiHomog_num_381f962a8479
import Theorems.hex_7e.hex_29.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_isMultiHomog_den_b8412c92fdca
import Theorems.hex_ff.hex_fd.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_num_den_not_mem_c51964657b3c
import Theorems.hex_b6.hex_e3.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_exists_unit_e7832c878c51
import Theorems.hex_93.hex_59.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_GraphIsometric_norm_factor_6adade5e21d3
import Theorems.hex_c1.hex_87.Thm_P2M_GroundTheory_Heights__Heights_HilbertSamuel_ChangeOfModel_exists_linForm_not_mem_f14275273c1a


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
set_option linter.unusedSectionVars false
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.HilbertSamuel
open MvPolynomial ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.AI.I1 ReciprocityTheory.ChartRestriction.G.AI.I4
open GroundTheory.Heights₂.Heights.HilbertSamuel.GraphIsometric
namespace GroundTheory.Heights₂.Heights.HilbertSamuel.GraphIsometric
theorem _root_.solution : GraphIsometric.Statement := by
  intro K _ ι ι₂ _ _ P d A B₁ B B₁' B' hP hBP ha hh hpl hpr
  classical
  have hPp : P.IsPrime := hP.2.1.1
  choose j hj using ChangeOfModel.exists_linForm_not_mem hP hBP
  obtain ⟨hf, hg⟩ := num_den_not_mem hPp A hj B.a
  refine ⟨num A j B.a, den A j B.a, _, _, isMultiHomog_num A j B.a, isMultiHomog_den A j B.a, hf, hg, ?_,
    divCycle_eq_of_local fun W hW hΓW hrel => exists_unit hBP j B.a hW hΓW hrel, ?_⟩
  · intro x
    rw [hpl.1, hpr.1, ha]
    rcases x with k | k
    · have e1 : pullDeg Sum.inl B.a (Sum.inl k : K ⊕ K) = B.a k := Sum.inl_injective.extend_apply _ _ _
      have e2 : pullDeg Sum.inr B.a (Sum.inl k : K ⊕ K) = 0 := by
        rw [pullDeg, Function.extend_apply' _ _ _ (by rintro ⟨_, h⟩; cases h)]
        rfl
      rw [e1, e2]
      simp [Finset.sum_apply, Pi.single_apply]
    · have e1 : pullDeg Sum.inl B.a (Sum.inr k : K ⊕ K) = 0 := by
        rw [pullDeg, Function.extend_apply' _ _ _ (by rintro ⟨_, h⟩; cases h)]
        rfl
      have e2 : pullDeg Sum.inr B.a (Sum.inr k : K ⊕ K) = B.a k := Sum.inr_injective.extend_apply _ _ _
      rw [e1, e2]
      simp [Finset.sum_apply, Pi.single_apply]
      omega
  · intro z hz
    set x : (Σ k, ι k) → ℂ := fun p => z (inlV p) with hxdef
    set y : (Σ k, ι₂ k) → ℂ := fun q => z (inrV q) with hydef
    have hev : ∀ p : MRing ι,
        eval z (map (Int.castRingHom ℂ) (rename (inlV (ι₂ := ι₂)) p)) = eval x (map (Int.castRingHom ℂ) p) := by
      intro p
      rw [map_rename, eval_rename]
      rfl
    have hx : x ∈ mcPts P := by
      refine ⟨fun k => hz.1 (Sum.inl k), fun p hp => ?_⟩
      rw [← hev]
      refine hz.2 _ ?_
      rw [graphIdeal, RingHom.mem_ker, graphMap_rename_inlV, Ideal.Quotient.eq_zero_iff_mem.mpr hp, map_zero]
    have hlin : ∀ q, eval z (map (Int.castRingHom ℂ) (rename inlV (linForm A q))) = linApply A x q := by
      intro q
      rw [hev]
      simp [linForm, linApply]
    have hyev : ∀ q, eval z (map (Int.castRingHom ℂ) (X (inrV q) : MRing (Sum.elim ι ι₂))) = y q := by
      intro q
      simp [hydef]
    have hminor : ∀ k (j₁ j₂ : ι₂ k),
        y ⟨k, j₁⟩ * linApply A x ⟨k, j₂⟩ = y ⟨k, j₂⟩ * linApply A x ⟨k, j₁⟩ := by
      intro k j₁ j₂
      have h := hz.2 _ (minor_mem P A k j₁ j₂)
      simp only [map_sub, map_mul, hlin, hyev] at h
      exact sub_eq_zero.mp h
    have hAx : ∀ k, ∃ j', linApply A x ⟨k, j'⟩ ≠ 0 := by
      intro k
      by_contra hall
      push Not at hall
      choose i hi using hx.1
      obtain ⟨N, hN⟩ := hBP k i
      let φ : MRing ι →+* ℂ := (eval x).comp (map (Int.castRingHom ℂ))
      have hle : P ⊔ Ideal.span (Set.range fun j' : ι₂ k => linForm A ⟨k, j'⟩) ≤ RingHom.ker φ := by
        refine sup_le (fun p hp => RingHom.mem_ker.mpr (hx.2 p hp))
          (Ideal.span_le.mpr (Set.range_subset_iff.mpr fun j' => ?_))
        show φ _ = 0
        simpa [φ, linForm, linApply] using hall j'
      have h0 := RingHom.mem_ker.mp (hle hN)
      have hne : φ ((∏ k', (X ⟨k', i k'⟩ : MRing ι)) ^ N) ≠ 0 := by
        simp only [φ, map_pow, map_prod, RingHom.comp_apply, map_X, eval_X]
        exact pow_ne_zero _ (Finset.prod_ne_zero_iff.mpr fun k' _ => hi k')
      exact hne h0
    choose jx hjx using hAx
    set c : K → ℂ := fun k => y ⟨k, jx k⟩ / linApply A x ⟨k, jx k⟩ with hcdef
    have hyc : ∀ q : Σ k, ι₂ k, y q = c q.1 * linApply A x q := by
      rintro ⟨k, j₁⟩
      simp only [hcdef]
      rw [div_mul_eq_mul_div, eq_div_iff (hjx k)]
      exact hminor k j₁ (jx k)
    have hc : ∀ k, c k ≠ 0 := by
      intro k hck
      obtain ⟨j₁, hj₁⟩ := hz.1 (Sum.inr k)
      have h := hyc ⟨k, j₁⟩
      rw [hck, zero_mul] at h
      exact hj₁ h
    have hB' : B'.h z = (∏ k, ‖c k‖ ^ B.a k) * B.h (linApply A x) := by
      rw [hpr.2 z, ← B.smul c _ hc]
      congr 1
      funext q
      exact hyc q
    have hB₁' : B₁'.h z = B.h (linApply A x) := by
      rw [hpl.2 z]
      exact hh x hx
    rw [hB', hB₁', num, den]
    simp only [map_prod, map_mul, map_pow, hlin, hyev, hyc, norm_prod, norm_mul, norm_pow]
    rw [← mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun k _ => ?_
    exact norm_factor (norm_ne_zero_iff.mpr (hc k)) _ _
end GroundTheory.Heights₂.Heights.HilbertSamuel.GraphIsometric
