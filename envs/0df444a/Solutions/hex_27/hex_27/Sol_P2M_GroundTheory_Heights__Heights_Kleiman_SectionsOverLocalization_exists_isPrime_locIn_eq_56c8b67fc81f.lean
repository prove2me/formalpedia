-- Prove2me | solution 1 for P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_exists_isPrime_locIn_eq_56c8b67fc81f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-29T00:26:30.991262+00:00
-- url     : https://prove2.me/submissions/0078542e-82da-4222-bc79-114150fb80ce

import Mathlib
import Definitions.hex_2a.hex_4b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsExtraTer
import Definitions.hex_d8.hex_18.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_MemClosureOfMemChartRing
import Definitions.hex_23.hex_82.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ExistsSumEqOneOfMulEqOne
import Theorems.hex_03.hex_9f.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_locIn_eq_of_le_powMulMem_d6aee0d3a73b
import Theorems.hex_a4.hex_1d.Thm_P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
import Theorems.hex_71.hex_47.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
import Theorems.hex_df.hex_31.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
import Theorems.hex_9a.hex_d7.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
import Theorems.hex_be.hex_39.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
import Theorems.hex_d2.hex_dc.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
import Theorems.hex_6e.hex_2e.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] P2M_GroundTheory_Heights__Heights_FieldNumbers_coeff_coeffForm_479fc53ecb0b
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inl_cf800eeefdc0
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphChart_inr_5752766cb86f
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inl_e5151bbcbb99
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphDeg_inr_05307116a180
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inl_a98b1bd84bb6
attribute [local simp] P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_graphVec_inr_d374066e8f0f



set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open ReciprocityTheory.ChartRestriction.G.ArakelovGeometry.KH (chartRingOver)
noncomputable section
variable {S : Type} [CommRing S] {Ω : Type} [Field Ω] [Algebra S Ω]
namespace GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
theorem _root_.solution {A B : Subalgebra S Ω} (hAB : A ≤ B) {e : Ω} (he : e ∈ A)
    (hB : B ≤ powMulMem A e he) (p : Ideal A) (hp : p.IsPrime) (hep : (⟨e, he⟩ : A) ∉ p) :
    ∃ P : Ideal B, P.IsPrime ∧ IndefiniteRowSideFullHecke.Kleiman2.locIn B P = IndefiniteRowSideFullHecke.Kleiman2.locIn A p := by
  have hpow : ∀ M : ℕ, (⟨e, he⟩ : A) ^ M ∉ p := fun M h => hep (hp.mem_of_pow_mem M h)
  let P : Ideal B :=
    { carrier := {b | ∃ M : ℕ, ∃ a ∈ p, e ^ M * (b : Ω) = (a : Ω)}
      add_mem' := by
        rintro b b' ⟨M, a, ha, hab⟩ ⟨M', a', ha', hab'⟩
        refine ⟨M + M', ⟨e, he⟩ ^ M' * a + ⟨e, he⟩ ^ M * a',
          p.add_mem (p.mul_mem_left _ ha) (p.mul_mem_left _ ha'), ?_⟩
        simp only [Subalgebra.coe_add, Subalgebra.coe_mul, SubmonoidClass.coe_pow]
        rw [← hab, ← hab']
        ring
      zero_mem' := ⟨0, 0, p.zero_mem, by simp⟩
      smul_mem' := by
        rintro c b ⟨M, a, ha, hab⟩
        obtain ⟨K, hK⟩ := hB c.2
        refine ⟨K + M, ⟨_, hK⟩ * a, p.mul_mem_left _ ha, ?_⟩
        simp only [smul_eq_mul, Subalgebra.coe_mul]
        rw [← hab]
        ring }
  have hmemP : ∀ b : B, b ∈ P ↔ ∃ M : ℕ, ∃ a ∈ p, e ^ M * (b : Ω) = (a : Ω) := fun _ => Iff.rfl
  have hPprime : P.IsPrime := by
    refine ⟨?_, ?_⟩
    · rw [Ideal.ne_top_iff_one, hmemP]
      rintro ⟨M, a, ha, hab⟩
      apply hpow M
      convert ha using 1
      exact Subtype.ext (by simpa using hab)
    · intro b b' hbb
      obtain ⟨M, a, ha, hab⟩ := (hmemP _).mp hbb
      obtain ⟨K, hK⟩ := hB b.2
      obtain ⟨K', hK'⟩ := hB b'.2
      have h1 : (⟨e, he⟩ : A) ^ M * ((⟨_, hK⟩ : A) * ⟨_, hK'⟩) = ⟨e, he⟩ ^ (K + K') * a := by
        apply Subtype.ext
        simp only [Subalgebra.coe_mul, SubmonoidClass.coe_pow]
        rw [← hab]
        simp only [Subalgebra.coe_mul]
        ring
      have h2 : (⟨e, he⟩ : A) ^ M * ((⟨_, hK⟩ : A) * ⟨_, hK'⟩) ∈ p := by
        rw [h1]; exact p.mul_mem_left _ ha
      rcases hp.mem_or_mem h2 with h3 | h3
      · exact absurd h3 (hpow M)
      rcases hp.mem_or_mem h3 with h4 | h4
      · exact Or.inl ⟨K, _, h4, rfl⟩
      · exact Or.inr ⟨K', _, h4, rfl⟩
  have heP : (⟨e, hAB he⟩ : B) ∉ P := by
    rintro ⟨M, a, ha, hab⟩
    apply hpow (M + 1)
    convert ha using 1
    apply Subtype.ext
    simp only [SubmonoidClass.coe_pow]
    rw [← hab, pow_succ]
  have hcomap : P.comap (Subalgebra.inclusion hAB) = p := by
    ext a
    rw [Ideal.mem_comap]
    constructor
    · rintro ⟨M, a', ha', hab⟩
      have h1 : (⟨e, he⟩ : A) ^ M * a = a' := by
        apply Subtype.ext
        simpa using hab
      have h2 : (⟨e, he⟩ : A) ^ M * a ∈ p := by rw [h1]; exact ha'
      rcases hp.mem_or_mem h2 with h3 | h3
      · exact absurd h3 (hpow M)
      · exact h3
    · intro ha
      exact ⟨0, a, ha, by simp⟩
  refine ⟨P, hPprime, ?_⟩
  rw [locIn_eq_of_le_powMulMem hAB he hB P hPprime heP, hcomap]
end GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
