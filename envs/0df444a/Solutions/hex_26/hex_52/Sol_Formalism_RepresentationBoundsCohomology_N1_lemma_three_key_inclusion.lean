-- Prove2me | solution 1 for Formalism.RepresentationBoundsCohomology.N1.lemma_three_key_inclusion
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-27T23:37:20.694794+00:00
-- url     : https://prove2.me/submissions/e0628312-3a8f-4db3-b244-8841ecfbc21a

import Definitions.hex_21.hex_5a.Def_Formalism_WachLatticeTwists_WachProductBases_Statement
import Definitions.hex_23.hex_18.Def_Formalism_LagrangeIdealLifts_CocyclePolynomialDivision_CompsOfMemMap
import Definitions.hex_ff.hex_d8.Def_Formalism_WachLatticeTwists_WachProductBases_WachProductProofs_LemmaThreeTameExponent
import Theorems.hex_d7.hex_d0.Thm_Formalism_RepresentationBoundsCohomology_N1_mcomps_of_mem_span

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.N1
open Finset
namespace Formalism.RepresentationBoundsCohomology.N1
theorem _root_.solution : ProductBasisInclusion := by
  intro O A _ _ _ S D' D _ _ _ _ Φ N₂' N'' N₂ N' M h aa' g hU hΦ hinj hle haa hP52 hP51 hg
  obtain ⟨e, he⟩ := (hU (S.Q ^ (M + h) * g)).exists
  suffices hs : ∀ j, e j ∈ aa' by
    rw [he]
    exact Ideal.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ (hs j))
  intro j
  rw [haa]
  intro n hn
  have h1 : (S.Q ^ (M + h) * g) • Φ n ∈ Submodule.span A (Φ '' (N'' : Set D')) := by
    have : (S.Q ^ (M + h) * g) • Φ n = S.Q ^ h • (g • (S.Q ^ M • Φ n)) := by
      simp only [smul_smul]
      congr 1
      ring
    rw [this]
    exact hP51 _ (hg _ (hP52 n hn))
  obtain ⟨m, hm, hx⟩ := mcomps_of_mem_span (S.φ : A →+* A) S.ε Φ N'' hΦ S.hℓ.pos S.φ_ε hU h1
  have h2 : (S.Q ^ (M + h) * g) • Φ n = ∑ j : Fin S.ℓ, S.ε ^ (j : ℕ) • Φ (e j • n) := by
    conv_lhs => rw [he]
    rw [Finset.sum_smul]
    refine sum_congr rfl fun j _ => ?_
    rw [hΦ, mul_smul]
  have h3 : ∑ j : Fin S.ℓ, S.ε ^ (j : ℕ) • Φ ((fun j => e j • n - m j) j) = 0 := by
    simp only [map_sub, smul_sub, sum_sub_distrib]
    rw [← h2, ← hx, sub_self]
  have h4 := hinj (fun j => e j • n - m j)
    (fun j => N₂'.sub_mem (N₂'.smul_mem _ hn) (hle (hm j))) h3 j
  have h5 : e j • n = m j := sub_eq_zero.1 h4
  rw [h5]
  exact hm j
end Formalism.RepresentationBoundsCohomology.N1
