-- Prove2me | Definitions.hex_c2.hex_fb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelWeilUnitaryConvergentOfSiegelWeilConvergen
-- name    : Development_AbelianVarietyTheory_Proofs_FlagMeasures_SiegelWeilUnitaryConvergentOfSiegelWeilConvergen
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-28T23:22:41.482538+00:00
-- url     : https://prove2.me/theorems/c2fb541d-94a8-53b3-89b3-1d2885fcf384
-- title:
--   Siegel Weil Unitary Convergent Of Siegel Weil Convergen
-- statement:
--   Definitions and structural lemmas for Siegel Weil Unitary Convergent Of Siegel Weil Convergen, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/SiegelWeilUnitaryConvergentOfSiegelWeilConvergen.lean

import Mathlib
import Definitions.hex_fc.hex_42.Def_Formalism_UnipotentAdelicQuotients_SiegelWeilUnitaryConvergent
import Definitions.hex_3d.hex_ac.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CasimirVolumeRatios_AdeleLC
import Definitions.hex_ad.hex_3a.Def_Development_AbelianVarietyTheory_BlockTheory_SiegelWeilLocal_SiegelWeilGramDensity
import Definitions.hex_1a.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNontrivialAdeleCharTrivialOnTotallyReal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix TensorProduct NumberField IsDedekindDomain MeasureTheory Topology
open HeckeCharacterZeroLocus.SiegelWeilU
namespace GlobalTheory.SiegelWeilConvCompare
section Zero
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [MeasurableSpace V] [Subsingleton V]
end Zero
section HermTop
variable {F E : Type} [Field F] [Field E] [Algebra F E] [FiniteDimensional F E]
  (R : Type) [CommRing R] [Algebra F R] [TopologicalSpace R] [IsTopologicalRing R]
def tensHomeo {κ : Type} [Finite κ] (b : Module.Basis κ F E) : R ⊗[F] E ≃ₜ (κ → R) :=
  haveI : IsModuleTopology R (R ⊗[F] E) := ⟨rfl⟩
  haveI : ContinuousAdd (R ⊗[F] E) := IsModuleTopology.toContinuousAdd R (R ⊗[F] E)
  { toEquiv := (Algebra.TensorProduct.basis R b).equivFun.toEquiv
    continuous_toFun :=
      IsModuleTopology.continuous_of_linearMap (Algebra.TensorProduct.basis R b).equivFun.toLinearMap
    continuous_invFun :=
      IsModuleTopology.continuous_of_linearMap (Algebra.TensorProduct.basis R b).equivFun.symm.toLinearMap }
end HermTop
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelWeilGramDensity in

def SiegelFormulaCc : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E), IsCMExt F E σ →
    ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J →
    ∀ (n : ℕ), 1 ≤ n → 2 * n < M →
    ∀ (T : Matrix (Fin n) (Fin n) E) (hT : IsHermND σ T),
    ∀ (ψ : AddChar (AF F) ℂ), IsCharAF F ψ →
    ∀ (b : Module.Basis (Fin 2) F E)
      (Φ : (Fin n → Fin M → AF F ⊗[F] E) → ℂ)
      (Φinf : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ)
      (Φf : (Fin n → Fin M → Af F ⊗[F] E) → ℂ)
      (Φv : ∀ v : HeightOneSpectrum (𝓞 F), (Fin n → Fin M → Fv F v ⊗[F] E) → ℂ),
      IsProdInfFin Φ Φinf Φf → IsSmoothCc F E Φinf → IsPureFin b Φf Φv →
      AllSome (fun μ : Measure (HA (AF F) σ J) => IsHaarH F E σ M J μ) fun μ =>
      AllSome (fun 𝓕 : Set (HA (AF F) σ J) => IsFDH F E σ M J μ 𝓕) fun 𝓕 =>
      AllSome (fun dX : Measure (Fin n → Fin M → Ainf F ⊗[F] E) =>
          SdW F E σ M J (Ainf F) (psiInf F ψ) n dX) fun dXinf =>
      AllSome (fun dS : Measure (HermR (Ainf F) σ n) =>
          SdHerm F E σ (Ainf F) (psiInf F ψ) n dS) fun dSinf =>
      AllSome (fun dX : ∀ v : HeightOneSpectrum (𝓞 F), Measure (Fin n → Fin M → Fv F v ⊗[F] E) =>
          ∀ v, SdW F E σ M J (Fv F v) (psiV F ψ v) n (dX v)) fun dXv =>
      AllSome (fun dS : ∀ v : HeightOneSpectrum (𝓞 F), Measure (HermR (Fv F v) σ n) =>
          ∀ v, SdHerm F E σ (Fv F v) (psiV F ψ v) n (dS v)) fun dSv =>
      AllSome (fun g : HermR (Ainf F) σ n → ℂ =>
          IsGramDensity (Ainf F) σ J dXinf dSinf Φinf g) fun ginf =>
      AllSome (fun g : ∀ v : HeightOneSpectrum (𝓞 F), HermR (Fv F v) σ n → ℂ =>
          ∀ v, IsGramDensity (Fv F v) σ J (dXv v) (dSv v) (Φv v) (g v)) fun gv =>
        Multipliable (fun v => gv v (hermOf (Fv F v) σ T hT.1)) ∧
        meanC μ 𝓕 (thetaS F E σ M J Φ (gramFibre σ J T)) =
          ginf (hermOf (Ainf F) σ T hT.1) * ∏' v, gv v (hermOf (Fv F v) σ T hT.1)
end GlobalTheory.SiegelWeilConvCompare


