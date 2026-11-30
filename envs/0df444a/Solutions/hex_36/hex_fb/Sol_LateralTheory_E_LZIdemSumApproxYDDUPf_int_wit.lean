-- Prove2me | solution 1 for LateralTheory.E.LZIdemSumApproxYDDUPf.int_wit
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-29T20:32:16.781435+00:00
-- url     : https://prove2.me/submissions/e4d15c58-2b11-4ace-bfbc-230cc99e019b

import Definitions.hex_23.hex_5b.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApprox
import Definitions.hex_27.hex_39.Def_Development_EtaleCohomology_EtaleSheaves_LZIdemSumApproxYDDUPf
import Theorems.hex_eb.hex_ef.Thm_LateralTheory_E_LZIdemSumApproxYDDUPf_aeval_mem
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6



set_option autoImplicit false
noncomputable section
open LateralTheory.E.StandardEtaleChartsIdempotentGluing Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.LZIdemSumApproxYDDUPf
variable {A K : Type} [CommRing A] [Field K] [Algebra A K]
namespace LateralTheory.E.LZIdemSumApproxYDDUPf
theorem _root_.solution (t x : K) (hx : IsIntegral (Algebra.adjoin A {t}) x) :
    ∃ T : Set A, T.Finite ∧ ∀ (A' : Type) [CommRing A'] [Algebra A' K] (φ : A' →+* A),
      algebraMap A' K = (algebraMap A K).comp φ → T ⊆ Set.range φ →
      IsIntegral (Algebra.adjoin A' {t}) x := by
  obtain ⟨p, hm, hp⟩ := hx
  have hq : ∀ n, ∃ q : A[X], aeval t q = (p.coeff n : K) := by
    intro n
    have : (p.coeff n : K) ∈ (aeval t : A[X] →ₐ[A] K).range := by
      rw [← Algebra.adjoin_singleton_eq_range_aeval]; exact (p.coeff n).2
    obtain ⟨q, hq⟩ := this
    exact ⟨q, hq⟩
  choose q hq using hq
  refine ⟨⋃ n ∈ Finset.range (p.natDegree + 1), ((q n).coeffs : Set A),
    Set.Finite.biUnion (Finset.finite_toSet _) (fun _ _ => Finset.finite_toSet _), ?_⟩
  intro A' _ _ φ h hT
  let P : K[X] := p.map (algebraMap (Algebra.adjoin A {t}) K)
  have hPl : P ∈ Polynomial.lifts (algebraMap (Algebra.adjoin A' {t}) K) := by
    rw [Polynomial.lifts_iff_coeff_lifts]
    intro n
    rw [Polynomial.coeff_map]
    show (p.coeff n : K) ∈ Set.range (algebraMap (Algebra.adjoin A' {t}) K)
    have hmem : (p.coeff n : K) ∈ Algebra.adjoin A' {t} := by
      by_cases hn : n ≤ p.natDegree
      · rw [← hq n]
        refine aeval_mem φ h t (q n) fun k => ?_
        by_cases hk : (q n).coeff k = 0
        · exact ⟨0, by rw [hk, map_zero]⟩
        · exact hT (Set.mem_biUnion (x := n) (by simp; omega) (Polynomial.coeff_mem_coeffs hk))
      · rw [Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)]
        simp
    exact ⟨⟨_, hmem⟩, rfl⟩
  obtain ⟨q', hq'map, -, hq'm⟩ := Polynomial.lifts_and_natDegree_eq_and_monic hPl (hm.map _)
  refine ⟨q', hq'm, ?_⟩
  rw [← Polynomial.eval_map, hq'map, Polynomial.eval_map]
  exact hp
end LateralTheory.E.LZIdemSumApproxYDDUPf
