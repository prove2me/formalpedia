-- Prove2me | Definitions.hex_fa.hex_2e.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_UnitarySchrodingerLemmas_UnramifiedSchwartzDensity_SchCut
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-04T15:46:29.937118+00:00
-- url     : https://prove2.me/theorems/fa2e792e-8e8b-5bdb-b6bc-98d4b9f9a966
-- title:
--   Sch Cut
-- statement:
--   Definitions and structural lemmas for Sch Cut, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/UnitarySchrodingerModel/UnitarySchrodingerLemmas/UnramifiedSchwartzDensity/SchCut.lean

import Definitions.hex_dc.hex_5d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_UnitarySchrodingerModel_NDDefs
import Definitions.hex_35.hex_96.Def_CompanionTheory_SpectralGeometry_CountingDefinitions_AdelicEulerProducts_IsEulerProd
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory Topology
open scoped TensorProduct ENNReal NNReal Matrix
namespace PositivityTheory.PfSWUS.SchInf
open GlobalTheory.CompanionTheory.SW
def FamCont : Prop :=
  ∀ (N : ℕ) (X : Type) [TopologicalSpace X] (μ' : Measure (Fin N → ℝ)), μ'.IsAddHaarMeasure →
  ∀ (n : X → Measure (Fin N → ℝ)) (c : X) (O : Set X), IsOpen O → c ∈ O →
  (∀ f : (Fin N → ℝ) → ℝ≥0∞, Measurable f → ∫⁻ y, f y ∂μ' ≠ ⊤ →
      ∀ U : Set X, IsOpen U → U.Nonempty → ∃ s ∈ U, ∫⁻ y, f y ∂(n s) ≠ ⊤) →
  (∀ s₀ ∈ O, ∃ (L Linv : X → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ)) (Λ : X → ℝ≥0),
      ContinuousAt L c ∧ ContinuousAt Linv c ∧ ContinuousAt Λ c ∧
      (∀ s ∈ O, ∀ y, Linv s (L s y) = y) ∧ ∀ s ∈ O, n s = Λ s • (n s₀).map (L s)) →
  ∀ g : (Fin N → ℝ) → ℂ, Continuous g → (∀ k : ℕ, ∃ C : ℝ, ∀ y, ‖g y‖ ≤ C * (1 + ‖y‖) ^ (-(k : ℝ))) →
    (∀ᶠ s in 𝓝 c, Integrable g (n s)) ∧ ContinuousAt (fun s => ∫ y, g y ∂(n s)) c
def SecInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
  ∀ (n : ℕ) (c : HermR (Ainf F) σ n), IsUnit (c : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det →
  ∃ O : Set (HermR (Ainf F) σ n), IsOpen O ∧ c ∈ O ∧ ∀ S₀ ∈ O,
    ∃ h hinv : HermR (Ainf F) σ n → Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E),
      ContinuousOn h O ∧ ContinuousOn hinv O ∧
      ∀ S ∈ O, h S * hinv S = 1 ∧ hinv S * h S = 1 ∧
        (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) =
          cT (sigR (Ainf F) σ) (h S) * (S₀ : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) * h S
def CoordInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
  ∀ (n M : ℕ), ∃ (N : ℕ) (eV : (Fin n → Fin M → Ainf F ⊗[F] E) ≃+ (Fin N → ℝ)), Continuous eV ∧ Continuous eV.symm ∧
    ∃ L : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E) → (Fin N → ℝ) →L[ℝ] (Fin N → ℝ), Continuous L ∧
      ∀ g X, eV (rmul (Ainf F) X g) = L g (eV X)
def ScaleInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
  ∀ (n M : ℕ) (μ : Measure (Fin n → Fin M → Ainf F ⊗[F] E)) (ν : Measure (HermR (Ainf F) σ n)),
    μ.IsAddHaarMeasure → ν.IsAddHaarMeasure →
  ∃ A C : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E) → ℝ≥0,
    ContinuousOn A {g | IsUnit g.det} ∧ ContinuousOn C {g | IsUnit g.det} ∧
    ∀ g : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E), IsUnit g.det →
      A g ≠ 0 ∧ C g ≠ 0 ∧ μ.map (fun X => rmul (Ainf F) X g) = A g • μ ∧
      ∀ τ : HermR (Ainf F) σ n → HermR (Ainf F) σ n,
        (∀ S, (τ S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)) = cT (sigR (Ainf F) σ) g * S * g) → ν.map τ = C g • ν
def FinOpen : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
  ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (n : ℕ)
    (μ : Measure (Fin n → Fin M → Ainf F ⊗[F] E)) (ν : Measure (HermR (Ainf F) σ n))
    (m : HermR (Ainf F) σ n → Measure (Fin n → Fin M → Ainf F ⊗[F] E)),
    μ.IsAddHaarMeasure → ν.IsAddHaarMeasure → IsGramFib (Ainf F) σ J n μ ν m →
  ∀ f : (Fin n → Fin M → Ainf F ⊗[F] E) → ℝ≥0∞, Measurable f → ∫⁻ X, f X ∂μ ≠ ⊤ →
  ∀ U : Set (HermR (Ainf F) σ n), IsOpen U → U.Nonempty → ∃ S ∈ U, ∫⁻ X, f X ∂(m S) ≠ ⊤
def DensInt : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E), IsCMExt F E σ →
  ∀ (M : ℕ) (J : Matrix (Fin M) (Fin M) E), IsHermND σ J → ∀ (n : ℕ)
    (μ : Measure (Fin n → Fin M → Ainf F ⊗[F] E)) (ν : Measure (HermR (Ainf F) σ n))
    (m : HermR (Ainf F) σ n → Measure (Fin n → Fin M → Ainf F ⊗[F] E)),
    μ.IsAddHaarMeasure → ν.IsAddHaarMeasure → IsGramFib (Ainf F) σ J n μ ν m →
  ∀ φ : (Fin n → Fin M → Ainf F ⊗[F] E) → ℂ, Continuous φ → Integrable φ μ →
    (∀ S : HermR (Ainf F) σ n, IsUnit (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det → Integrable φ (m S)) →
    ContinuousOn (fun S => ∫ X, ‖φ X‖ ∂(m S)) {S | IsUnit (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det} →
  ∀ K : Set (HermR (Ainf F) σ n), IsCompact K → K ⊆ {S | IsUnit (S : Matrix (Fin n) (Fin n) (Ainf F ⊗[F] E)).det} →
    ∫ X in gramR (Ainf F) σ J ⁻¹' (Subtype.val '' K), φ X ∂μ = ∫ S in K, (∫ X, φ X ∂(m S)) ∂ν
end PositivityTheory.PfSWUS.SchInf
end


