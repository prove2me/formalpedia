-- Prove2me | solution 1 for GlobalTheory.FixedNormCls.finite_valuation_ne_one
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T18:51:08.938845+00:00
-- url     : https://prove2.me/submissions/7c62f0cd-c61c-47cb-9257-78cf9fab176a

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet
import Theorems.hex_2f.hex_b5.Thm_GlobalTheory_FixedNormCls_ord_eq_zero_iff
import Theorems.hex_3e.hex_27.Thm_GlobalTheory_FixedNormCls_count_spanSingleton
import Theorems.hex_1f.hex_d8.Thm_GlobalTheory_SmGL_ord_eq_zero_iff
import Theorems.hex_cb.hex_b7.Thm_ReciprocityTheory_Neutral_Bridge_HCFR_count_spanSingleton


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open scoped TensorProduct nonZeroDivisors
open GlobalTheory GlobalTheory.FixedNormCls
namespace GlobalTheory.FixedNormCls
theorem _root_.solution (L : Type) [Field L] [NumberField L] {x : L} (hx : x ≠ 0) :
    {w : HeightOneSpectrum (𝓞 L) | w.valuation L x ≠ 1}.Finite := by
  have h := FractionalIdeal.finite_factors (FractionalIdeal.spanSingleton (𝓞 L)⁰ x)
  refine (Filter.eventually_cofinite.1 h).subset fun w hw h0 => hw ?_
  rw [count_spanSingleton w hx] at h0
  exact (ord_eq_zero_iff w hx).1 h0
end GlobalTheory.FixedNormCls
