-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.resOntoK_of_resSatL
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T03:58:32.36986+00:00
-- url     : https://prove2.me/submissions/e2f1ac2b-8aa0-458b-a62c-cf637794b27d

import Definitions.hex_58.hex_b2.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementG
import Definitions.hex_9a.hex_58.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementF
import Definitions.hex_40.hex_0d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_MulEarlyModP
import Definitions.hex_17.hex_73.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_DischargeHeightBound
import Definitions.hex_ee.hex_27.Def_Formalism_ThetaLogCoordinates_TraceIsometryWeights_FinalM
import Definitions.hex_1e.hex_03.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_GramBoundUnconditionalOfSat
import Theorems.hex_b5.hex_1f.Thm_Formalism_GM_GammaExpansion_IsPD_congr
import Theorems.hex_8b.hex_b2.Thm_Formalism_GM_gammaIntegralityLemmas_AllMono_congr
import Theorems.hex_e8.hex_f5.Thm_Formalism_GM_gammaIntegralityLemmas_IVP_congr
import Theorems.hex_b1.hex_4c.Thm_Formalism_InvariantFactorPaths_L4_initPart_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames Formalism.InvariantFactorPaths.PW MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {K r : ℕ} [NeZero r]
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution (LL : Letters (K + 1)) {q : ℕ} (J : Fin q → ℕ) (M : Fin q → WithTop ℤ) (ρ : Fin r)
    (c0 : ℕ) (h : ResSatL p LL J M ρ c0) : ResOntoK p LL J M ρ := by
  classical
  unfold ResOntoK
  unfold ResSatL at h
  intro x hx
  obtain ⟨b, hb⟩ := IsLocalization.exist_integer_multiples_of_finset (nonZeroDivisors ℤ_[p])
    (x.support.image fun m => MvPolynomial.coeff m x)
  have hb' : ∀ m, ∃ y : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] y = (b : ℤ_[p]) • MvPolynomial.coeff m x := by
    intro m
    by_cases hm : m ∈ x.support
    · obtain ⟨y, hy⟩ := hb _ (Finset.mem_image_of_mem _ hm)
      exact ⟨y, hy⟩
    · refine ⟨0, ?_⟩
      have h0 : MvPolynomial.coeff m x = 0 := by
        by_contra hne
        exact hm (MvPolynomial.mem_support_iff.2 hne)
      rw [h0, smul_zero, map_zero]
  choose y hy using hb'
  have hbx : algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p]) • x ∈ IntPol p (Fin (K + 1) × Fin r) := by
    refine LinearMap.mem_range.2 ⟨∑ m ∈ x.support, monomial m (y m), ?_⟩
    change MvPolynomial.map (algebraMap ℤ_[p] ℚ_[p]) (∑ m ∈ x.support, monomial m (y m)) = _
    rw [map_sum]
    conv_rhs => rw [← MvPolynomial.support_sum_monomial_coeff x]
    rw [Finset.smul_sum]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [MvPolynomial.map_monomial, hy m, MvPolynomial.smul_monomial]
    congr 1
  obtain ⟨g, hgY, hgI, hge⟩ := h _ (Submodule.smul_mem _ _ hx) hbx
  have hs0 : algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p]) ≠ 0 :=
    IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors b.2
  have hp0 : ((p : ℚ_[p]) ^ c0) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.2 (Fact.out : p.Prime).ne_zero)
  refine ⟨((p : ℚ_[p]) ^ c0 * algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p]))⁻¹ • g, Submodule.smul_mem _ _ hgY, ?_⟩
  rw [initPart_smul, hge, smul_smul, smul_smul]
  have h1 : ((p : ℚ_[p]) ^ c0 * algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p]))⁻¹ * (p : ℚ_[p]) ^ c0
      * algebraMap ℤ_[p] ℚ_[p] (b : ℤ_[p]) = 1 := by
    field_simp
  rw [h1, one_smul]
end Formalism.InvariantFactorPaths.L4
