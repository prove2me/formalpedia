-- Prove2me | solution 1 for GlobalTheory.Adelic.ker_constantCoeff_eq_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-04T01:25:58.875512+00:00
-- url     : https://prove2.me/submissions/6a2c7f18-e6ae-4dec-971f-02eda6a4b456

import Mathlib
import Definitions.hex_dd.hex_99.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsHeightIffOfDegreeEq
import Definitions.hex_5d.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerConstantCoeffEqSpan
import Theorems.hex_b4.hex_ab.Thm_GlobalTheory_QCoh_mem_support_iff


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Adelic
open CategoryTheory Limits AlgebraicGeometry TopologicalSpace MvPolynomial NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory.ChowHt GlobalTheory.ProjSpace
namespace GlobalTheory.Adelic
theorem _root_.solution (σ R : Type) [CommRing R] :
    RingHom.ker (constantCoeff : MvPolynomial σ R →+* R) = Ideal.span (Set.range X) := by
  ext p
  rw [RingHom.mem_ker, ← Set.image_univ, mem_ideal_span_X_image, constantCoeff_eq]
  refine ⟨fun h m hm => ?_, fun h => ?_⟩
  · by_contra! H
    obtain rfl : m = 0 := Finsupp.ext fun i => H i (Set.mem_univ i)
    exact mem_support_iff.1 hm h
  · by_contra H
    obtain ⟨i, -, hi⟩ := h 0 (mem_support_iff.2 H)
    exact hi rfl
end GlobalTheory.Adelic
