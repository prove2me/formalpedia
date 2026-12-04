-- Prove2me | solution 1 for GroundTheory.Global.valued_irreducible_valuationInteger
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:31:53.345155+00:00
-- url     : https://prove2.me/submissions/612ac415-1549-4bb5-ab9a-3fffe8fc03b1

import Mathlib
import Definitions.hex_02.hex_6d.Def_GroundTheory_GlobalFields_GlobalReciprocity_Frobenius
import Definitions.hex_8b.hex_f5.Def_GroundTheory_GlobalFields_GlobalReciprocity_LocalSurjective
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_3a.hex_2f.Def_GroundTheory_GlobalFields_ClassFieldConsequences_RayClassFieldLocal
import Theorems.hex_54.hex_50.Thm_GroundTheory_Global_isEquiv_valuation_valued
import Theorems.hex_ef.hex_65.Thm_GroundTheory_Global_valued_adicCompletion_surjective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField ValuativeRel GroundTheory.LocalField SemiLocal WithZero
open scoped Pointwise
noncomputable section
variable {K : Type*} [Field K] [NumberField K] (v : HeightOneSpectrum (𝓞 K))
namespace GroundTheory.Global
theorem _root_.solution {ϖ : 𝒪[v.adicCompletion K]} (hϖ : Irreducible ϖ) :
    Valued.v (ϖ : v.adicCompletion K) = exp (-1 : ℤ) := by
  have he := isEquiv_valuation_valued v
  have hne : Valued.v (ϖ : v.adicCompletion K) ≠ 0 := by
    rw [Ne, Valuation.zero_iff]
    exact_mod_cast hϖ.ne_zero
  have hlt : Valued.v (ϖ : v.adicCompletion K) < 1 :=
    he.lt_one_iff_lt_one.1 (valuation_lt_one_of_mem_maximalIdeal (uniformizer_mem_maximalIdeal hϖ))
  obtain ⟨y, hy⟩ := valued_adicCompletion_surjective (K := K) v (exp (-1 : ℤ))
  have hexp : exp (-1 : ℤ) < 1 := by
    rw [← exp_zero, exp_lt_exp]
    norm_num
  have hy1 : valuation (v.adicCompletion K) y < 1 := he.lt_one_iff_lt_one.2 (hy ▸ hexp)
  have hymem : (⟨y, hy1.le⟩ : 𝒪[v.adicCompletion K]) ∈ 𝓂[v.adicCompletion K] := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff,
      (Valuation.integer.integers (valuation (v.adicCompletion K))).isUnit_iff_valuation_eq_one]
    exact hy1.ne
  have hyϖ : valuation (v.adicCompletion K) y ≤ valuation (v.adicCompletion K) ϖ := by
    have hs := hϖ.maximalIdeal_eq_setOfPred_le_v_coe (v := valuation (v.adicCompletion K))
    have h2 : (⟨y, hy1.le⟩ : 𝒪[v.adicCompletion K]) ∈ (𝓂[v.adicCompletion K] : Set _) := hymem
    rw [hs] at h2
    exact h2
  have hyϖ' := (he y ϖ).1 hyϖ
  rw [hy] at hyϖ'
  rw [← exp_log hne] at hyϖ' hlt ⊢
  rw [← exp_zero, exp_lt_exp] at hlt
  rw [exp_le_exp] at hyϖ'
  congr 1
  omega
end GroundTheory.Global
