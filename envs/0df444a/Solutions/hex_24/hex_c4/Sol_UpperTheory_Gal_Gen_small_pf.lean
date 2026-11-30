-- Prove2me | solution 1 for UpperTheory.Gal.Gen.small_pf
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-30T15:52:32.812151+00:00
-- url     : https://prove2.me/submissions/05939eee-a24a-454f-95a1-52f98c71f052

import Definitions.hex_a8.hex_31.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_StLocB
import Definitions.hex_14.hex_bb.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_SeparatingAlgebras_SmallPf
import Theorems.hex_a6.hex_ac.Thm_GroundTheory_Automorphic_Cartan_dominantEquivDoubleCoset_apply
import Theorems.hex_95.hex_ea.Thm_GroundTheory_Automorphic_GLnLocal_quotientEquivLattice_mk
import Theorems.hex_01.hex_35.Thm_GroundTheory_Automorphic_Measures_adUnipotentHom_apply
import Theorems.hex_c8.hex_50.Thm_GroundTheory_Automorphic_coinvariantsTranslate_mk
import Theorems.hex_25.hex_d4.Thm_GroundTheory_Automorphic_frobenius_apply
import Theorems.hex_50.hex_e5.Thm_GroundTheory_Automorphic_frobenius_symm_apply
import Theorems.hex_d2.hex_83.Thm_GroundTheory_LocalField_coe_homeomorphOfIsAlgebraic
import Theorems.hex_2d.hex_f7.Thm_GroundTheory_LocalField_modulus_eq_zero
import Theorems.hex_d6.hex_85.Thm_GroundTheory_LocalField_modulus_one
import Theorems.hex_b5.hex_fe.Thm_GroundTheory_LocalField_modulus_zero
import Theorems.hex_32.hex_4f.Thm_GroundTheory_LocalField_residueAlgEquiv_residue
import Theorems.hex_18.hex_0b.Thm_GroundTheory_LocalField_unitsEquivResidueProd_fst
import Theorems.hex_35.hex_67.Thm_GroundTheory_LocalField_unitsEquivResidueProd_symm_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Automorphic.Cartan.dominantEquivDoubleCoset_apply
attribute [local simp] GroundTheory.Automorphic.GLnLocal.quotientEquivLattice_mk
attribute [local simp] GroundTheory.Automorphic.Measures.adUnipotentHom_apply
attribute [local simp] GroundTheory.Automorphic.coinvariantsTranslate_mk
attribute [local simp] GroundTheory.Automorphic.frobenius_apply
attribute [local simp] GroundTheory.Automorphic.frobenius_symm_apply
attribute [local simp] GroundTheory.LocalField.coe_homeomorphOfIsAlgebraic
attribute [local simp] GroundTheory.LocalField.modulus_eq_zero
attribute [local simp] GroundTheory.LocalField.modulus_one
attribute [local simp] GroundTheory.LocalField.modulus_zero
attribute [local simp] GroundTheory.LocalField.residueAlgEquiv_residue
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_fst
attribute [local simp] GroundTheory.LocalField.unitsEquivResidueProd_symm_apply



set_option autoImplicit false
open MeasureTheory GroundTheory.Automorphic GroundTheory.Automorphic.Spherical UpperTheory.Gal.Gen
namespace UpperTheory.Gal.Gen
theorem _root_.solution :
    UpperTheory.Gal.Gen.SymEx → UpperTheory.Gal.Gen.StarEx → UpperTheory.Gal.Gen.NullZero → UpperTheory.Gal.Gen.DensCont → UpperTheory.Gal.Gen.Small := by
  intro hSym hStar hNull hDens n Φ hΦ δ hδ
  obtain ⟨P, hPmem, hPprod, hPpoly⟩ := hSym n Φ
  obtain ⟨Ψ, hΨ, hPΨ⟩ := hPpoly hΦ
  obtain ⟨Q, hQmem, hQ⟩ := hStar n P hPmem
  obtain ⟨-, -, hcont, hnorm⟩ := hDens n 0 le_rfl one_pos
  obtain ⟨M, hM⟩ := (isCompact_univ : IsCompact (Set.univ : Set (Fin n → UnitAddCircle))).exists_bound_of_continuousOn
    (hcont P).continuousOn
  set c : ℝ := 1 / (M ^ 2 + 1) with hc
  have hc0 : 0 < c := by positivity
  let g : (Fin n → UnitAddCircle) → ℝ := fun θ => 1 - c * ‖evalAt (pt θ) P‖ ^ 2
  have hg0 : ∀ θ, 0 ≤ g θ := by
    intro θ
    have h1 : ‖evalAt (pt θ) P‖ ≤ M := hM θ (Set.mem_univ _)
    have h2 : ‖evalAt (pt θ) P‖ ^ 2 ≤ M ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) h1 2
    have h3 : c * ‖evalAt (pt θ) P‖ ^ 2 ≤ 1 := by
      rw [hc, div_mul_eq_mul_div, one_mul, div_le_one (by positivity)]
      linarith
    simp only [g]
    linarith
  have hg1 : ∀ θ, g θ ≤ 1 := by
    intro θ
    simp only [g]
    have : 0 ≤ c * ‖evalAt (pt θ) P‖ ^ 2 := by positivity
    linarith
  let pk : ℕ → LaurentRing n := fun k => (1 - (c : ℂ) • (P * Q)) ^ k
  have hpk_mem : ∀ k, pk k ∈ symmetricLaurent n := by
    intro k
    exact Subalgebra.pow_mem _ (Subalgebra.sub_mem _ (Subalgebra.one_mem _)
      (Subalgebra.smul_mem _ (Subalgebra.mul_mem _ hPmem hQmem) _)) k
  have hpk_eval : ∀ k θ, evalAt (pt θ) (pk k) = ((g θ : ℝ) : ℂ) ^ k := by
    intro k θ
    simp only [pk, g, map_pow, map_sub, map_one, map_smul, map_mul, smul_eq_mul]
    rw [hQ (pt θ) (hnorm θ), Complex.mul_conj']
    push_cast
    ring
  have hF : ∀ k θ, ‖evalAt (pt θ) (pk k)‖ ^ 2 = (g θ ^ k) ^ 2 := by
    intro k θ
    rw [hpk_eval, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hg0 θ)]
  have hlim : Filter.Tendsto (fun k => ∫ θ, ‖evalAt (pt θ) (pk k)‖ ^ 2) Filter.atTop
      (nhds (∫ _θ : Fin n → UnitAddCircle, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => (1 : ℝ)) (fun k => ?_) (integrable_const _)
      (fun k => Filter.Eventually.of_forall (fun θ => ?_)) ?_
    · exact ((hcont (pk k)).norm.pow 2).aestronglyMeasurable
    · rw [hF, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
      exact pow_le_one₀ (pow_nonneg (hg0 θ) _) (pow_le_one₀ (hg0 θ) (hg1 θ))
    · filter_upwards [hNull n Ψ hΨ] with θ hθ
      have hP0 : evalAt (pt θ) P ≠ 0 := by rw [hPΨ]; exact hθ
      have hlt : g θ < 1 := by
        simp only [g]
        have : 0 < c * ‖evalAt (pt θ) P‖ ^ 2 := by
          have := norm_pos_iff.mpr hP0
          positivity
        linarith
      simp only [hF]
      have h := (tendsto_pow_atTop_nhds_zero_of_lt_one (hg0 θ) hlt).pow 2
      simpa using h
  rw [MeasureTheory.integral_zero] at hlim
  obtain ⟨k, hk⟩ := ((tendsto_order.1 hlim).2 δ hδ).exists
  refine ⟨pk k, hpk_mem k, fun z hz => ?_, hk.le⟩
  have hP0 : evalAt z P = 0 := by
    rw [hPprod]
    exact Finset.prod_eq_zero (Finset.mem_univ 1) (by simpa using hz)
  simp only [pk, map_pow, map_sub, map_one, map_smul, map_mul, hP0, zero_mul, smul_zero, sub_zero, one_pow]
end UpperTheory.Gal.Gen
