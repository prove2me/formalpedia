-- Prove2me | solution 1 for GlobalTheory.FixedNormCls.valuation_conj
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T18:48:13.73344+00:00
-- url     : https://prove2.me/submissions/165189bb-c5b4-4a7d-9c65-77307e6e33c8

import Mathlib
import Definitions.hex_94.hex_43.Def_GroundTheory_GlobalFields_SemilocalAlgebras_Galois
import Definitions.hex_b2.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FixedUnitsFinitelyManyNorms
import Definitions.hex_f3.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsRootSelectionUnitaryRankOne
import Definitions.hex_34.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalNormOutsideFiniteSet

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
theorem _root_.solution (L : Type) [Field L] [NumberField L] (c : L →ₐ[ℚ] L) (hc : ∀ x, c (c x) = x)
    (w : HeightOneSpectrum (𝓞 L)) (x : L) :
    w.valuation L (c x) = (conjEquiv c hc • w).valuation L x := by
  have h := GroundTheory.Global.SemiLocal.valuation_smul (conjEquiv c hc) (conjEquiv c hc • w) x
  have e : conjEquiv c hc • conjEquiv c hc • w = w := by
    rw [smul_smul]
    have : conjEquiv c hc * conjEquiv c hc = 1 := AlgEquiv.ext hc
    rw [this, one_smul]
  rw [e] at h
  exact h
end GlobalTheory.FixedNormCls
