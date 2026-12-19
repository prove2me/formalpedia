-- Prove2me | Definitions.hex_b3.hex_97.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_PerDeriv
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_PerDeriv
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-12-18T13:20:41.304353+00:00
-- url     : https://prove2.me/theorems/b397acfe-0aa7-5aa6-bd33-028531e6829c
-- title:
--   Per Deriv
-- statement:
--   Definitions and structural lemmas for Per Deriv, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/IdeleGenerators/PerDeriv.lean

import Definitions.hex_f3.hex_d2.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_IdeleGenerators_WeightChange
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_5c.hex_2f.Thm_Formalism_FourierDecayAlt_P_CapelliCoordinates_Sup_lie
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_09.hex_37.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_FieldEq_s
import Theorems.hex_a8.hex_df.Thm_Formalism_L2_SG_Pf_BunEx_Unip_exp
import Theorems.hex_bc.hex_1f.Thm_Formalism_MainNotions_Pk_EvD_toL
import Theorems.hex_cf.hex_ee.Thm_Formalism_MainNotions_Proposition5Numerics_IsMH_C
import Theorems.hex_57.hex_a1.Thm_GlobalTheory_ChooseForms_single
import Theorems.hex_7b.hex_6b.Thm_GlobalTheory_GalTheta_IsTr_single
import Theorems.hex_ef.hex_5b.Thm_GlobalTheory_KaUnique_IsComb_single
import Theorems.hex_e7.hex_49.Thm_GlobalTheory_NewPrime_IsChar_single
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val
import Theorems.hex_e5.hex_32.Thm_UpperTheory_V_ThmBab_a

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Topology Neutral.B1 Formalism.L2.Host GlobalTheory.CuspRep
namespace UpperTheory.V.Sd.Eis
abbrev NA (F : Type) [Field F] [NumberField F] : Type := BlockIx 2 1 → Ad F
def cterm {F : Type} [Field F] [NumberField F] [MeasurableSpace (NA F)] (μ : Measure (NA F)) (D : Set (NA F)) (φ : GA F 2 → ℂ)
    (g : GA F 2) : ℂ := ∫ x in D, φ (unip x * g) ∂μ
def Cocpt {A : Type} [AddCommGroup A] [TopologicalSpace A] (Γ : AddSubgroup A) : Prop :=
  ∃ C : Set A, IsCompact C ∧ ∀ x, ∃ γ ∈ Γ, x - γ ∈ C
def SmCont : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (a : ℕ) (φ : TR.Sm F a), IsOpen {k | TR.finRep F a k φ = φ} → Continuous φ.1
def PerMean : Prop :=
  ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [LocallyCompactSpace A] [SecondCountableTopology A] [T2Space A]
    [MeasurableSpace A] [BorelSpace A] (Γ : AddSubgroup A) [Countable Γ], Cocpt Γ → ∀ (μ : Measure A) [μ.IsAddHaarMeasure] (D : Set A),
    IsAddFundamentalDomain Γ D μ → μ D ≠ ⊤ ∧ ∀ f : A → ℂ, (∀ γ ∈ Γ, ∀ x, f (γ + x) = f x) →
      (Continuous f → IntegrableOn f D μ) ∧ (∀ y, ∫ x in D, f (x + y) ∂μ = ∫ x in D, f x ∂μ) ∧
      ∀ e : A ≃ₜ+ A, (∀ x, e x ∈ Γ ↔ x ∈ Γ) → ∫ x in D, f (e x) ∂μ = ∫ x in D, f x ∂μ
def PerDeriv : Prop :=
  ∀ (A : Type) [AddCommGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A] [SecondCountableTopology A]
    [MeasurableSpace A] [BorelSpace A] (Γ : AddSubgroup A), Cocpt Γ → ∀ (μ : Measure A) (D : Set A), μ D ≠ ⊤ →
    ∀ f f' : A → ℝ → ℂ, Continuous (Function.uncurry f) → Continuous (Function.uncurry f') → (∀ γ ∈ Γ, ∀ x, f (γ + x) = f x) →
      (∀ γ ∈ Γ, ∀ x, f' (γ + x) = f' x) → (∀ x t, HasDerivAt (f x) (f' x t) t) →
      HasDerivAt (fun t => ∫ x in D, f x t ∂μ) (∫ x in D, f' x 0 ∂μ) 0
def BlockTop : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], LocallyCompactSpace (NA F) ∧ SecondCountableTopology (NA F) ∧ T2Space (NA F) ∧
    Countable (ratN F 2 1) ∧ Cocpt (ratN F 2 1) ∧ Continuous (fun x : NA F => (unip x : GA F 2)) ∧
    ∀ x : NA F, unip x = aff 1 (x ⟨(0, 1), by decide⟩)
def CtBasic : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [MeasurableSpace (NA F)] [BorelSpace (NA F)] (μ : Measure (NA F)) [μ.IsAddHaarMeasure]
    (D : Set (NA F)), IsAddFundamentalDomain (ratN F 2 1) D μ → ∀ φ : GA F 2 → ℂ, Continuous φ → (∀ γ g, φ (ratGL F 2 γ * g) = φ g) →
    (∀ g, IntegrableOn (fun x : NA F => φ (unip x * g)) D μ) ∧ (∀ (x : Ad F) g, cterm μ D φ (aff 1 x * g) = cterm μ D φ g) ∧
    ∀ (a : Fˣ) g, cterm μ D φ (aff (diagUnits F a) 0 * g) = cterm μ D φ g
def CtLie : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [MeasurableSpace (NA F)] [BorelSpace (NA F)] (μ : Measure (NA F))
    [μ.IsAddHaarMeasure] (D : Set (NA F)), IsAddFundamentalDomain (ratN F 2 1) D μ → ∀ φ : TR.Sm F 2,
    (∀ γ g, φ.1 (ratGL F 2 γ * g) = φ.1 g) → IsOpen {k | TR.finRep F 2 k φ = φ} → ∀ X : TR.Lie F 2,
    ((∀ γ g, (TR.lie F 2 X φ).1 (ratGL F 2 γ * g) = (TR.lie F 2 X φ).1 g) ∧ Continuous (TR.lie F 2 X φ).1) ∧
    ∀ (c : ℝ → GL (Fin 2) (TR.Rinf F)), Continuous c → (∀ s t, c (s + t) = c s * c t) →
      HasDerivAt (fun t => TR.toL (c t).val) X 0 → ∀ g,
      HasDerivAt (fun t => cterm μ D φ.1 (g * TR.infGL F 2 (c t))) (cterm μ D (TR.lie F 2 X φ).1 g) 0
def LieAlg : Prop :=
  ∀ (h : GL (Fin 2) ℝ) (p : Fin 2 → Fin 2 → ℂ) (κ : ℂ), p 0 0 + p 1 1 = 0 → p 0 1 - p 1 0 = Complex.I * κ →
    p 0 0 - p 1 1 = Complex.I * (p 0 1 + p 1 0) →
    ∑ i, ∑ j, (((h⁻¹).val * Matrix.single (0 : Fin 2) (1 : Fin 2) (1 : ℝ) * h.val) i j : ℝ) * p i j = 0 →
    ∑ i, ∑ j, (((h⁻¹).val * Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℝ) * h.val) i j : ℝ) * p i j = κ / 2
def CentLie : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (k : ℕ) (c : Pl F → ℕ) (ω : HChar F), IsOfFinOrder ω →
    ∀ φ : TR.Sm F 2, IsHol k c ω φ → ∀ v, TR.Eop v 0 0 φ + TR.Eop v 1 1 φ = 0
def CtLeft : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] [MeasurableSpace (NA F)] [BorelSpace (NA F)] (μ : Measure (NA F))
    [μ.IsAddHaarMeasure] (D : Set (NA F)), IsAddFundamentalDomain (ratN F 2 1) D μ → ∀ (k : ℕ) (c : Pl F → ℕ) (ω : HChar F),
    IsOfFinOrder ω → ∀ φ : TR.Sm F 2, IsHol k c ω φ → ∀ (u : TR.Rinf F) (y : ℝ → (TR.Rinf F)ˣ),
    (∀ t v, (y t).val v = Real.exp (t * u v)) → ∀ g,
    HasDerivAt (fun t => cterm μ D φ.1 (TR.infGL F 2 (aff (y t) 0) * g)) ((k : ℂ) / 2 * ((∑ v, u v : ℝ) : ℂ) * cterm μ D φ.1 g) 0
def RayFin : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (H : Subgroup (Ideles F)), (∀ a : Fˣ, diagUnits F a ∈ H) →
    (∀ y : (TR.Rinf F)ˣ, (∀ v, 0 < y.val v) → TR.infId F y ∈ H) → {u : (Af F)ˣ | finId F u ∈ H} ∈ 𝓝 1 →
    IsOpen (H : Set (Ideles F)) ∧ H.FiniteIndex
def CharPick : Prop :=
  ∀ (T : Type) [CommGroup T] (U₀ : Subgroup T), U₀.FiniteIndex → ∀ f₀ : T → ℂ, f₀ ≠ 0 → (∀ t, ∀ u ∈ U₀, f₀ (t * u) = f₀ t) →
    ∃ (χ : T →* ℂˣ) (L : (T → ℂ) →ₗ[ℂ] ℂ), (∀ u ∈ U₀, χ u = 1) ∧ L f₀ ≠ 0 ∧
      ∀ (U : Subgroup T), U.FiniteIndex → ∀ f : T → ℂ, (∀ t, ∀ u ∈ U, f (t * u) = f t) → ∀ s, L (fun t => f (t * s)) = (χ s : ℂ) * L f
def AbsPow : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] [IsTotallyReal F] (s : ℝ), ∃ ν : HChar F,
    (∀ y : (TR.Rinf F)ˣ, (∀ v, 0 < y.val v) → ((ν.1 (TR.infId F y) : ℂˣ) : ℂ) = (((∏ v, y.val v) ^ s : ℝ) : ℂ)) ∧
    ∀ w, ν.UnrAt w ∧ ((ν.val w : ℂˣ) : ℂ) = (((Formalism.ConjugateSelfDual.normV w : ℝ) ^ (-s) : ℝ) : ℂ)
end UpperTheory.V.Sd.Eis


