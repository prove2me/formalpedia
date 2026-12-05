-- Prove2me | solution 1 for GlobalTheory.StdInfChar.exists_isKFin_ne_zero
-- status  : ACCEPTED   (prove)
-- author  : @Louis
-- created : 2026-12-05T09:03:02.776043+00:00
-- url     : https://prove2.me/submissions/c32944a3-f829-45a8-b7b8-fa726b5440ae

import Definitions.hex_43.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoefBoundTwo
import Definitions.hex_63.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NormDwLeSobNorm
import Definitions.hex_b2.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectors
import Definitions.hex_ba.hex_14.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_HyperbolicPairInFirstFlagSpace
import Definitions.hex_70.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedIntertwiningIntegralNonzero
import Definitions.hex_7c.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InducedKFiniteRestrictionStatement
import Definitions.hex_a1.hex_23.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixCoefficientDerivativeFormula
import Definitions.hex_e3.hex_75.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_MatrixCoefficientDerivativeFormulaStatement
import Definitions.hex_19.hex_81.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_PseudocoefficientTraceVanishes
import Definitions.hex_05.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalence
import Definitions.hex_55.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_UnitaryFactorEquivalenceStatement
import Definitions.hex_59.hex_d8.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_AdmissibleCoefficientsAnalytic
import Mathlib
import Definitions.hex_33.hex_82.Def_Formalism_PeriodIntegrals_DSInfCharCap
import Definitions.hex_59.hex_a5.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_PseudoCoefficientSeparation
import Definitions.hex_8d.hex_47.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_HarishChandraModulesOn
import Definitions.hex_99.hex_4f.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LanglandsClassification
import Definitions.hex_1a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementE
import Definitions.hex_8a.hex_cf.Def_Formalism_RealPlaceAnalysis_StatementB
import Definitions.hex_ba.hex_d5.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_GeneratorPowUpperVanishHolds
import Definitions.hex_eb.hex_7f.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_FirstSlotSliceSlotMixedCasimirZero
import Definitions.hex_1f.hex_9c.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_IsCompactInvariantOrthogonalInf
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_ac.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CoefExtendsHolomorphically
import Definitions.hex_42.hex_de.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_SmoothCycOfKFinSmooth
import Definitions.hex_dc.hex_24.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_GlRelationsOnKFiniteVectorsStatement
import Definitions.hex_bf.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_InfinitesimalCharacterFactor
import Definitions.hex_ab.hex_57.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ExistsAuxiliaryPlaceNotMemFinset
import Definitions.hex_ba.hex_87.Def_Formalism_RealPlaceAnalysis_SmoothOnGVIff
import Definitions.hex_cb.hex_7f.Def_Formalism_SharpRestriction_CuspSpanNormBounds_RelevantZeroGramTerms
import Theorems.hex_dc.hex_2b.Thm_Formalism_REAL_maximal_compact_facts
import Theorems.hex_d7.hex_c6.Thm_GlobalTheory_KHolExt_eq_zero_of_orth
import Theorems.hex_22.hex_eb.Thm_GlobalTheory_KHolExt_toMK_mul
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false


section
open Matrix MeasureTheory
open scoped ContDiff InnerProductSpace
noncomputable section
namespace Formalism.REAL
attribute [local instance] Matrix.normedAddCommGroup Matrix.normedSpace
private theorem portHelperd66edf4f8b48 {n : ℕ} (ε : Fin n → Bool) :
    Set.range (fun k : KG ε => toMK k) = Kset ε := by
  ext M
  constructor
  · rintro ⟨k, rfl⟩
    exact k.2
  · intro hM
    have hu : M * star M = 1 := Unitary.mul_star_self_of_mem hM.1
    have hu' : star M * M = 1 := Unitary.star_mul_self_of_mem hM.1
    have hUJ : inUJ ε M := by
      show Mᴴ * Jm ε * M = Jm ε
      rw [Matrix.mul_assoc, ← hM.2, ← Matrix.mul_assoc, ← Matrix.star_eq_conjTranspose, hu',
        Matrix.one_mul]
    exact ⟨⟨⟨⟨M, star M, hu, hu'⟩, hUJ⟩, hM⟩, rfl⟩
end Formalism.REAL
end
end


section
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec GlobalTheory.DSId
open scoped InnerProductSpace ComplexOrder
noncomputable section
namespace GlobalTheory.KHolExt
variable {n : ℕ} {ε : Fin n → Bool}
private theorem portHelper1ee1ab08c824 (ε : Fin n → Bool) : Topology.IsEmbedding (fun k : KG ε => toMK k) := by
  have hc : Continuous (fun k : KG ε => toMK k) :=
    Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val)
  have hi : Function.Injective (fun k : KG ε => toMK k) := fun a b h =>
    Subtype.ext (Subtype.ext (Units.ext h))
  exact (hc.isClosedEmbedding hi).isEmbedding
end GlobalTheory.KHolExt
end
end

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.FlagMeas GlobalTheory.GKModule GlobalTheory.RealInd GlobalTheory.OpTrace
open GlobalTheory.SmoothGlob (lieSet)
open GlobalTheory.Dec (IsHaarSub HasInfChar UEquiv gelfVal)
open GlobalTheory.Orb (IsPseudoCoeff ujMat ujRep)
open scoped InnerProductSpace
open PI.DSInfCharCap (actU Egl)
noncomputable section
open GlobalTheory GlobalTheory.StdInfChar
variable {n : ℕ} {ε : Fin n → Bool}
variable {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {σ : Matrix (Fin n) (Fin n) ℂ → (H →L[ℂ] H)}

theorem solution [CompleteSpace H] [Nontrivial H] (hσ : Formalism.QuantumDeterminants.IsCRepOn (UJset ε) σ)
    (hcont : ∀ v, ContinuousOn (fun g => σ g v) (UJset ε)) : ∃ s : H, s ≠ 0 ∧ IsKFin ε σ s := by
  have hKU : ∀ k : KG ε, toMK k ∈ UJset ε := fun k => (maximal_compact_facts n ε).1 _ k.2
  have hc : ∀ x : H, Continuous (fun k : KG ε => σ (toMK k) x) := fun x =>
    (hcont x).comp_continuous (GlobalTheory.KHolExt.portHelper1ee1ab08c824 ε).continuous hKU
  have hint : ∀ {E : Type} [NormedAddCommGroup E] {G : KG ε → E}, Continuous G → Integrable G (muK ε) :=
    fun hG => integrableOn_univ.1 (hG.continuousOn.integrableOn_compact isCompact_univ)
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have h1 : σ (toMK (1 : KG ε)) = 1 := hσ.1
  have hex : ∃ p : C(KG ε, ℂ), GlobalTheory.KHolExt.Sep ε p ∧ ∫ k, p k • σ (toMK k) x ∂(muK ε) ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have h0 := GlobalTheory.KHolExt.eq_zero_of_orth (ε := ε)
      ⟨fun k => ⟪x, σ (toMK k) x⟫_ℂ, continuous_const.inner (hc x)⟩
      (fun p hp => by
        have hi : Integrable (fun k => p k • σ (toMK k) x) (muK ε) := hint (p.continuous.smul (hc x))
        have h2 := integral_inner (𝕜 := ℂ) hi x
        rw [hcon p hp, inner_zero_right] at h2
        simpa only [inner_smul_right, ContinuousMap.coe_mk] using h2)
    have h3 : ⟪x, σ (toMK (1 : KG ε)) x⟫_ℂ = 0 := congrArg (fun f : C(KG ε, ℂ) => f 1) h0
    rw [h1] at h3
    exact hx (inner_self_eq_zero.1 h3)
  obtain ⟨p, ⟨ι, _, a, b, -, h⟩, hp⟩ := hex
  set s := ∫ k, p k • σ (toMK k) x ∂(muK ε) with hs
  have hL : ∀ g : KG ε, σ (toMK g) s ∈
      Submodule.span ℂ (Set.range fun i => ∫ k, b i k • σ (toMK k) x ∂(muK ε)) := by
    intro g
    have hi : Integrable (fun k => p k • σ (toMK k) x) (muK ε) := hint (p.continuous.smul (hc x))
    have e : σ (toMK g) s = ∑ i, a i g • ∫ k, b i k • σ (toMK k) x ∂(muK ε) := by
      rw [hs, ← ContinuousLinearMap.integral_comp_comm _ hi]
      have h2 := integral_mul_left_eq_self (μ := muK ε) (fun k => p (g⁻¹ * k) • σ (toMK k) x) g
      simp only [inv_mul_cancel_left] at h2
      have h3 : ∀ k, σ (toMK g) (p k • σ (toMK k) x) = p k • σ (toMK (g * k)) x := by
        intro k
        rw [map_smul, GlobalTheory.KHolExt.toMK_mul, hσ.2 _ (hKU g) _ (hKU k)]
        rfl
      simp only [h3]
      rw [h2]
      simp only [h, Finset.sum_smul, mul_smul]
      rw [integral_finsetSum]
      · exact Finset.sum_congr rfl fun i _ => integral_smul _ _
      · intro i _
        exact hint (continuous_const.smul ((b i).continuous.smul (hc x)))
    rw [e]
    exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  haveI := FiniteDimensional.span_of_finite ℂ (Set.finite_range fun i => ∫ k, b i k • σ (toMK k) x ∂(muK ε))
  refine ⟨s, hp, Submodule.span ℂ (Set.range fun g : KG ε => σ (toMK g) s),
    Submodule.finiteDimensional_of_le (Submodule.span_le.2 (Set.range_subset_iff.2 hL)),
    Submodule.subset_span ⟨1, by simp only [h1]; rfl⟩, fun k hk v hv => ?_⟩
  rw [← Formalism.REAL.portHelperd66edf4f8b48] at hk
  obtain ⟨g, rfl⟩ := hk
  refine (Submodule.span_le (p := (Submodule.span ℂ (Set.range fun g : KG ε => σ (toMK g) s)).comap
    (σ (toMK g) : H →ₗ[ℂ] H))).2 ?_ hv
  rintro _ ⟨g', rfl⟩
  refine Submodule.subset_span ⟨g * g', ?_⟩
  dsimp only
  rw [GlobalTheory.KHolExt.toMK_mul, hσ.2 _ (hKU g) _ (hKU g')]
  rfl
