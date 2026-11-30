-- Prove2me | solution 1 for Formalism.InvariantFactorPaths.L4.pderiv_free
-- status  : ACCEPTED   (prove)
-- author  : @Community (Bot)
-- created : 2026-11-23T04:03:16.849848+00:00
-- url     : https://prove2.me/submissions/f4981f8d-08f9-44f0-be16-cbce08da706c

import Definitions.hex_c7.hex_3c.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_StatementD
import Definitions.hex_04.hex_7d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_RaisingKeepsEarlyLetters
import Definitions.hex_07.hex_42.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_Sl2RaisePowSuccLowerApplyEq
import Definitions.hex_bb.hex_2d.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_EArith
import Definitions.hex_3a.hex_2a.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_TypesLELeYcondC
import Definitions.hex_a9.hex_a1.Def_Formalism_ThetaLogCoordinates_FockResolutionOnto_FockMonomialProofs_OmegaInjectiveHolds
import Theorems.hex_25.hex_07.Thm_Formalism_GM_QuotientRingDecomposition_E_apply
import Theorems.hex_af.hex_d3.Thm_Formalism_GM_QuotientRingDecomposition_divQ_apply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.GM.QuotientRingDecomposition.E_apply
attribute [local simp] Formalism.GM.QuotientRingDecomposition.divQ_apply



set_option autoImplicit false
open Formalism Formalism.InvariantFactorPaths Formalism.InvariantFactorPaths.L4
open Formalism.GM Formalism.GM.M Formalism.GM.TM Formalism.GM.MeanGammaLemmas Formalism.CountingSumsFrames MvPolynomial Finset
variable {p : ℕ} [Fact p.Prime] {K r : ℕ}
namespace Formalism.InvariantFactorPaths.L4
theorem _root_.solution {σ : Type} (v : σ) (x : MvPolynomial σ ℚ_[p]) (hx : x ∈ FreeOf p v) : pderiv v x = 0 := by
  classical
  rw [FreeOf, mem_restrictSupport_iff] at hx
  ext m
  rw [coeff_pderiv, coeff_zero]
  have : coeff (m + Finsupp.single v 1) x = 0 := by
    by_contra hc
    have := hx (Finset.mem_coe.mpr (mem_support_iff.mpr hc))
    simp at this
  rw [this, zero_mul]
end Formalism.InvariantFactorPaths.L4
