-- Prove2me | solution 2 for GlobalTheory.NormUnitInert.Arith.descent
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-05T19:44:29.993599+00:00
-- url     : https://prove2.me/submissions/22e811d2-9707-4e8c-be49-46718477c378

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_24.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NatCastMemOfPlace
import Definitions.hex_97.hex_22.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_NormNatCoprime
import Definitions.hex_b4.hex_02.Def_Formalism_SharpRestriction_GlobalSchurBounds_GlobalRankLatticeProofs_EqOfLeOfAbsNormEq
import Definitions.hex_b6.hex_7d.Def_Formalism_LocalRingCardinality_ConjSqrtMinusD
import Definitions.hex_22.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormProdCmEmbeddingsEqOneOfInert
import Theorems.hex_f0.hex_f0.Thm_GlobalTheory_NormUnitInert_Arith_cancel_coe
import Theorems.hex_62.hex_a1.Thm_Formalism_L2_Th1_A_IsDer_map_mul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsLocalization
open scoped nonZeroDivisors
open GlobalTheory GlobalTheory.NormUnitInert GlobalTheory.NormUnitInert.Arith
variable {K : Type*} [Field K] [NumberField K]
variable (c : K ≃+* K) (p : ℕ) [hp : Fact p.Prime] (𝔞 𝔟 : Submodule (𝓞 K) K)
variable {c p 𝔞 𝔟}
namespace GlobalTheory.NormUnitInert.Arith
theorem _root_.solution (hst : ∀ P : Ideal (𝓞 K), P.IsPrime → P ≠ ⊥ → ((p : ℕ) : 𝓞 K) ∈ P →
      P.map (RingOfIntegers.mapRingEquiv c) = P)
    {I : Ideal (𝓞 K)} (hC : Cnd c 𝔞 I) {P : Ideal (𝓞 K)} (hPp : P.IsPrime) (hP0 : P ≠ ⊥)
    (hpP : ((p : ℕ) : 𝓞 K) ∈ P) (hIP : I ≤ P) :
    ∃ I', Cnd c 𝔞 I' ∧ Ideal.absNorm I' < Ideal.absNorm I := by
  obtain ⟨I', rfl⟩ := Ideal.dvd_iff_le.mpr hIP
  have hI' : I' ≠ ⊥ := by
    rintro rfl
    exact hC.1 (by rw [Ideal.mul_bot])
  refine ⟨I', ⟨hI', cancel_coe hP0 ?_⟩, ?_⟩
  · have h := hC.2
    rw [Ideal.map_mul, hst P hPp hP0 hpP, coeSubmodule_mul, coeSubmodule_mul, mul_assoc] at h
    exact h
  · rw [map_mul]
    have h1 : Ideal.absNorm P ≠ 1 := fun h => hPp.ne_top (Ideal.absNorm_eq_one_iff.mp h)
    have h0 : Ideal.absNorm P ≠ 0 := fun h => hP0 (Ideal.absNorm_eq_zero_iff.mp h)
    have h0' : Ideal.absNorm I' ≠ 0 := fun h => hI' (Ideal.absNorm_eq_zero_iff.mp h)
    have h2 : 2 ≤ Ideal.absNorm P := by omega
    have h3 : 1 ≤ Ideal.absNorm I' := by omega
    nlinarith
end GlobalTheory.NormUnitInert.Arith
