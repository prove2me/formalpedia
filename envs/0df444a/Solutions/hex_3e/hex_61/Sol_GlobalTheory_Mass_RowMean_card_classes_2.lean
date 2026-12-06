-- Prove2me | solution 2 for GlobalTheory.Mass.RowMean.card_classes
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T22:51:01.836642+00:00
-- url     : https://prove2.me/submissions/d342122b-a2ae-499d-a744-74701b4fea73

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_b9.hex_32.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_DiscreteSeriesUnitary__MaxMass_96db7412d6455637
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_4e.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsForallHomEq
import Definitions.hex_f9.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitStabilizerMassEqWeightedSumFibres
import Definitions.hex_3f.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbitWeightedStabilizerSumTransportEquivariant
import Definitions.hex_5c.hex_53.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LatsDiscStable
import Definitions.hex_aa.hex_77.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_DefiniteUnitaryStabilizerSubspaceProd
import Definitions.hex_86.hex_61.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsUnimodularOverlatticeCyclicSplitDiscrimina
import Definitions.hex_e8.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CmDataMaximalRealSubfield
import Definitions.hex_de.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrbSumFibreEquiv
import Definitions.hex_83.hex_16.Def_Formalism_HermitianLattices_HermitianLatticesProofs_GenusCovol
import Theorems.hex_f6.hex_e5.Thm_Formalism_HermitianLatticesTheory_locBasic_sigma_spec
import Theorems.hex_5a.hex_23.Thm_GlobalTheory_NormOneSplit_card_norm_classes
import Theorems.hex_c7.hex_a6.Thm_GlobalTheory_NormOneSplit_exists_forall_hom_eq
import Theorems.hex_41.hex_0b.Thm_GlobalTheory_NormOneSplit_finite_hom
import Theorems.hex_11.hex_1c.Thm_GlobalTheory_NormOneSplit_mem_span_iff
import Theorems.hex_38.hex_3f.Thm_GlobalTheory_StdDefinite_cmData_maximalRealSubfield
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.Mass GlobalTheory.Mass.RowMean
open NumberField GlobalTheory.Mass Formalism.HermitianLatticesTheory GlobalTheory.Mass.SplitOver GlobalTheory.NormOneSplit
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [FiniteDimensional K V] [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V]
theorem solution (hK : IsCMUnram K) {T : ℕ} (hT : T.Prime)
    (hsp : ∀ P : Ideal (𝓞 K), P.IsMaximal → (T : 𝓞 K) ∈ P → Ideal.absNorm P = T ∧ (T : 𝓞 K) ∉ P ^ 2)
    (c : 𝓞 K) (hc : cj c = c)
    (hc' : ∀ r : 𝓞 K, r * c ∈ Ideal.span {(T : 𝓞 K)} → r ∈ Ideal.span {(T : 𝓞 K)}) :
    Nat.card {a : 𝓞 K ⧸ Ideal.span {(T : 𝓞 K)} // ∃ b : 𝓞 K, Ideal.Quotient.mk _ b = a ∧
      b * cj b - c ∈ Ideal.span {(T : 𝓞 K)}} = (T - 1) ^ fDeg K := by
  classical
  haveI := Fact.mk hT
  haveI := finite_hom (E := K) hT
  have hcm := GlobalTheory.StdDefinite.cmData_maximalRealSubfield hK
  have hcop : IsCoprime c (T : 𝓞 K) := by
    have h0 : ∀ ψ : 𝓞 K →+* ZMod T, ψ c ≠ 0 := by
      intro ψ hψ
      obtain ⟨u, hu⟩ := exists_forall_hom_eq (R := 𝓞 K) (T := T) (fun χ => if χ = ψ then 1 else 0)
      have := (mem_span_iff hT hsp _).1 (hc' u ((mem_span_iff hT hsp _).2 fun χ => ?_)) ψ
      · simp [hu] at this
      · rw [map_mul, hu]
        by_cases h1 : χ = ψ
        · rw [h1, hψ, mul_zero]
        · rw [if_neg h1, zero_mul]
    obtain ⟨u, hu⟩ := exists_forall_hom_eq (R := 𝓞 K) (T := T) (fun χ => (χ c)⁻¹)
    have : 1 - u * c ∈ Ideal.span {(T : 𝓞 K)} := (mem_span_iff hT hsp _).2 fun χ => by
      rw [map_sub, map_mul, hu, inv_mul_cancel₀ (h0 χ), map_one, sub_self]
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton'.1 this
    exact ⟨u, v, by rw [hv]; ring⟩
  have sp : ∀ r : 𝓞 K, ((cj r : 𝓞 K) : K) = star (r : K) := fun r =>
    locBasic_sigma_spec genusCovol_hinj star_algebraMap_ringOfIntegers_mem_range r
  have key := card_norm_classes _ K hcm T hT hsp c (by rw [← sp, hc]) hcop
  have hf : Module.finrank ℚ (maximalRealSubfield K) = fDeg K := by
    haveI := hK.1
    have h1 := Module.finrank_mul_finrank ℚ (maximalRealSubfield K) K
    have h2 := IsTotallyComplex.finrank K
    have h3 := InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces K
    rw [IsTotallyComplex.nrRealPlaces_eq_zero] at h3
    rw [hcm.deg2] at h1
    unfold fDeg
    omega
  rw [← hf, ← key]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun a => ⟨?_, ?_⟩)
  · rintro ⟨b, h1, h2⟩
    exact ⟨b, cj b, h1, sp b, h2⟩
  · rintro ⟨b, y, h1, h2, h3⟩
    refine ⟨b, h1, ?_⟩
    rwa [show cj b = y from RingOfIntegers.ext ((sp b).trans h2.symm)]
