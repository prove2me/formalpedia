-- Prove2me | Definitions.hex_d3.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
-- name    : Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_InertialOrderFifteenCharAuxiliaryPrimeSpec
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T03:52:49.08492+00:00
-- url     : https://prove2.me/theorems/d30430cb-3d61-567f-950e-f58f7e46eec7
-- title:
--   Inertial Order Fifteen Char Auxiliary Prime Spec
-- statement:
--   Definitions and structural lemmas for Inertial Order Fifteen Char Auxiliary Prime Spec, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/InertialOrderFifteenCharAuxiliaryPrimeSpec.lean

import Mathlib
import Definitions.hex_a4.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UniversalAnticyclotomicCharacterLaws
import Definitions.hex_b4.hex_89.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsOpenKerOfInfConn
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_a9.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsNatCongrOfAbsNormPrime
import Definitions.hex_cd.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HostCmEmbeddingProperties
import Definitions.hex_3f.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CompletelySplitPrimeHostPlaceProperties
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_2a.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EmbeddingClosedIntegral
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
import Definitions.hex_2a.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BijectiveCmType
import Definitions.hex_e9.hex_2d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MemZpowersOfTameGen
import Definitions.hex_03.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGeneratorSqEqOfSqMemZpowers
import Definitions.hex_af.hex_36.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ValuedPowSubOneLtOne
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_df.hex_13.Thm_GlobalTheory_HeckeGal_IsLAdicOf_loc_away
import Theorems.hex_e4.hex_4a.Thm_GlobalTheory_HeckeGal_Model_absPow_isAbsPow
import Theorems.hex_07.hex_2e.Thm_GlobalTheory_Mem_UnrAe_unr_ae_and_level

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
namespace GlobalTheory.GalChar
attribute [local instance 10000] isTorsionFree_field
section General
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] {l : ℕ} [Fact l.Prime]
  {O : Type} [CommRing O] [IsDomain O]
omit [NumberField E] in
theorem inQ_val (κ : FractionRing O →+* Qbar l) (r : G E Ω →* Oˣ) (g : G E Ω) :
    ((inQ κ r g : (Qbar l)ˣ) : Qbar l) = toQ κ (r g : Oˣ) := rfl
def AlmostIn {K : Type} [Field K] (ε : K →+* ℂ) (χ : HChar E) : Prop :=
  ∀ᶠ v in Filter.cofinite, ∃ y, ε y = ((χ.val v : ℂˣ) : ℂ)
theorem unr_ae (χ : HChar E) : ∀ᶠ v in Filter.cofinite, χ.UnrAt v := (GlobalTheory.Mem.UnrAe.unr_ae_and_level E χ).1
theorem absNorm_ne_zero (v : HeightOneSpectrum (𝓞 E)) : ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ≠ 0 := by
  exact_mod_cast fun h => v.ne_bot (Ideal.absNorm_eq_zero_iff.mp h)
theorem block_val (μ η : HChar E) (r : ℕ) (v : HeightOneSpectrum (𝓞 E)) :
    (((block μ η r).val v : ℂˣ) : ℂ) =
      ((μ * η⁻¹).val v : ℂˣ) * ((Ideal.absNorm v.asIdeal : ℕ) : ℂ) ^ (((r : ℝ) / 2 : ℝ) : ℂ) := by
  rw [block, HChar.val_mul, HChar.val_mul, HChar.val_mul, Units.val_mul, Units.val_mul, Units.val_mul,
    (Model.absPow_isAbsPow E _).2.1 v, mul_assoc]
  congr 3
  push_cast
  ring
theorem AlmostIn.block {K : Type} [Field K] {ε : K →+* ℂ} {μ η : HChar E} (h : AlmostIn ε μ)
    (hη : η.ValuesIn (1 / 2) ε) {r : ℕ} (hr : Odd r) : AlmostIn ε (block μ η r) := by
  obtain ⟨ρ, rfl⟩ := hr
  filter_upwards [h, unr_ae η] with v ⟨y, hy⟩ hv
  obtain ⟨z, hz⟩ := hη v hv
  refine ⟨y * z⁻¹ * (Ideal.absNorm v.asIdeal : K) ^ ρ, ?_⟩
  rw [block_val, map_mul, map_mul, map_inv₀, hy, hz, map_pow, map_natCast, HChar.val_mul, HChar.val_inv, Units.val_mul,
    Units.val_inv_eq_inv_val, HChar.valTw, mul_inv, ← Complex.cpow_neg, ← Complex.cpow_natCast, mul_assoc, mul_assoc,
    ← Complex.cpow_add _ _ (absNorm_ne_zero v), mul_assoc]
  congr 3
  push_cast
  ring
variable [TopologicalSpace O] {art : Ideles E →* Gab E Ω} {κ : FractionRing O →+* Qbar l} {ι : Qbar l ≃+* ℂ}
  {χ : HChar E} {n : (E →+* ℂ) → ℤ} {r : G E Ω →* Oˣ} {v : HeightOneSpectrum (𝓞 E)} {A : ValuationSubring Ω}
theorem IsGal.loc (h : IsGal art κ ι χ n r) (hv : ((l : ℕ) : 𝓞 E) ∉ v.asIdeal ∨ n = 0) {x : (v.adicCompletion E)ˣ}
    {σ : G E Ω} (hx : art (localIdele E v x) = toAb E Ω σ) : ι (toQ κ (r σ : Oˣ)) = ((χ.loc v x : ℂˣ) : ℂ) := by
  rw [← inQ_val, h.2.2.loc_away hv x σ hx, ι.apply_symm_apply]
section Coef
variable [IsDiscreteValuationRing O] [Algebra ℤ_[l] O] [Module.Finite ℤ_[l] O] [IsTopologicalRing O]
  (hO : IsAdic (IsLocalRing.maximalIdeal O))
  (hκ : ∀ z : ℤ_[l], κ (algebraMap O (FractionRing O) (algebraMap ℤ_[l] O z)) = algebraMap ℚ_[l] (Qbar l) (z : ℚ_[l]))
include hO hκ
end Coef
end General
section Statements
variable {R : Ranks} (H : Formalism.BasicNotions.Host R) {Ω : Type} [Field Ω] [Algebra H.E Ω] (cc : Ω ≃+* Ω)
  {e : Fin R.m → R.Psi → ℚ} (C : GlobalTheory.Mem.Chr.HFrame H e) (art : Ideles H.E →* Gab H.E Ω)
def HeckeTwistCharactersDeltaChi : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] [TopologicalSpace O] [IsTopologicalRing O], IsAdic (IsLocalRing.maximalIdeal O) →
    ∀ (κ : FractionRing O →+* Qbar l),
    (∀ z : ℤ_[l], κ (algebraMap O (FractionRing O) (algebraMap ℤ_[l] O z)) = algebraMap ℚ_[l] (Qbar l) (z : ℚ_[l])) →
    ∀ (ι : Qbar l ≃+* ℂ),
    ∀ (K : Type) [Field K] (ε : K →+* ℂ) (f f' : K →+* FractionRing O), (∀ x, ι (κ (f x)) = ε x) →
    (∀ x, ι (κ (f' x)) = starRingEnd ℂ (ε x)) →
    (∀ j, (C.mu0 j).ValuesIn 0 ε) → C.eta.ValuesIn (1 / 2) ε → (delAt H C l).ValuesIn 0 ε →
    ∀ pD : Finset (PlE H), (pD : Set (PlE H)) = placesOver H.E (if l = H.pde then H.pde' else H.pde) →
    ∃ (delta : G H.E Ω →* Oˣ) (chi1 : ℕ → Bool → (G H.E Ω →* Oˣ)),
      IsGal art κ ι (delAt H C l) 0 delta ∧
      (∀ (j : Fin R.m) (b : Bool), ∃ n,
        IsGal art κ (sideIso ι b) (block (C.mu0 j * delAt H C l) C.eta R.r) n (chi1 (j.1 + 1) b)) ∧
      IsOpen (delta.ker : Set (G H.E Ω)) ∧ AntiHom cc delta ∧ RamExactly delta ↑pD ∧
      (∀ v ∈ pD, ∀ A : ValuationSubring Ω, IsPlaceOver A v → Nat.card ((Ine (F := H.E) A).map delta) = 15) ∧
      (∀ v ∈ pD, Ideal.absNorm v.asIdeal % 15 = 1) ∧
      (∀ j b, Continuous (fun g => ((chi1 j b g : Oˣ) : O))) ∧
      (∀ j b v, v ∉ placesOver H.E l → (∀ k, v ∉ placesOver H.E (H.g k)) → v ∉ pD →
        ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := H.E) A, chi1 j b σ = 1) ∧
      (∀ j b, ∀ v ∈ pD, ∀ A : ValuationSubring Ω, IsPlaceOver A v →
        ∀ σ ∈ Ine (F := H.E) A, chi1 j b σ = if b then delta σ else (delta σ)⁻¹) ∧
      (∀ j b k v, v ∈ placesOver H.E (H.g k) → v ∉ placesOver H.E l →
        ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := H.E) A, chi1 j b σ ^ (H.g k - 1) = 1)
def ToricHeckeQuotientCharacter : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] [TopologicalSpace O] [IsTopologicalRing O], IsAdic (IsLocalRing.maximalIdeal O) →
    ∀ (κ : FractionRing O →+* Qbar l),
    (∀ z : ℤ_[l], κ (algebraMap O (FractionRing O) (algebraMap ℤ_[l] O z)) = algebraMap ℚ_[l] (Qbar l) (z : ℚ_[l])) →
    ∀ (ι : Qbar l ≃+* ℂ),
    ∀ (K : Type) [Field K] (ε : K →+* ℂ) (f f' : K →+* FractionRing O), (∀ x, ι (κ (f x)) = ε x) →
    (∀ x, ι (κ (f' x)) = starRingEnd ℂ (ε x)) →
    ∀ pD : Finset (PlE H), (pD : Set (PlE H)) = placesOver H.E (if l = H.pde then H.pde' else H.pde) →
    ∀ (delta : G H.E Ω →* Oˣ), IsGal art κ ι (delAt H C l) 0 delta →
    ∀ (O' : Type) [CommRing O'] [IsLocalRing O'] [Algebra O O'] [TopologicalSpace O'] [IsTopologicalRing O'],
    IsAdic (IsLocalRing.maximalIdeal O') → ((l : ℕ) : O') ∈ IsLocalRing.maximalIdeal O' →
    ∀ (j : Fin R.m) (b : Bool) (χ : HChar H.E) (c : R.Psi → ℤ), χ.TrivOn H.F → χ.HasInf (embPsi H) (fun τ => 2 * c τ) →
    (∀ v ∈ pD, ∀ x : (v.adicCompletion H.E)ˣ, x ^ (Ideal.absNorm v.asIdeal - 1) = 1 → χ.loc v x = 1) →
    (C.mu0 j).ValuesIn 0 ε → (delAt H C l).ValuesIn 0 ε → χ.ValuesIn 0 ε →
    ∀ S0 : Finset (PlE H), placesOver H.E l ⊆ ↑S0 → (∀ k, placesOver H.E (H.g k) ⊆ ↑S0) → pD ⊆ S0 →
    (∀ v, v ∉ S0 → χ.UnrAt v) →
    ∃ (lam0 : G H.E Ω →* Oˣ) (lamG : G H.E Ω →* O'ˣ) (Xv : PlE H → O'),
      (∃ n, IsGal art κ (sideIso ι b) (C.mu0 j * delAt H C l * χ⁻¹) n lam0) ∧
      lamG = (Units.map (algebraMap O O').toMonoidHom).comp lam0 ∧
      Continuous (fun g => ((lamG g : O'ˣ) : O')) ∧
      (∀ v, v ∉ S0 → ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := H.E) A, lamG σ = 1) ∧
      (∀ v ∈ pD, ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Ine (F := H.E) A, ∃ n : ℕ,
        (lamG σ * (Units.map (algebraMap O O').toMonoidHom (if b then delta σ else (delta σ)⁻¹))⁻¹) ^
          (Ideal.absNorm v.asIdeal ^ n) = 1) ∧
      AntiHom cc lamG ∧
      ∀ P, P ∉ S0 → ∀ A : ValuationSubring Ω, IsPlaceOver A P → ∀ σ : G H.E Ω, IsFrob (F := H.E) A (normV P) σ →
        Xv P = ((lamG σ : O'ˣ) : O')
def LocalisationCharacterSpec : Prop :=
  ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] [TopologicalSpace O] [IsTopologicalRing O], IsAdic (IsLocalRing.maximalIdeal O) →
    ∀ (κ : FractionRing O →+* Qbar l),
    (∀ z : ℤ_[l], κ (algebraMap O (FractionRing O) (algebraMap ℤ_[l] O z)) = algebraMap ℚ_[l] (Qbar l) (z : ℚ_[l])) →
    ∀ (ι : Qbar l ≃+* ℂ),
    ∀ (K : Type) [Field K] (ε : K →+* ℂ) (f : K →+* FractionRing O), (∀ x, ι (κ (f x)) = ε x) →
    ∀ (j : Fin R.m) (Q : Finset (PlE H)) (ψ : HChar H.E), IsPsi (H := H) l Q ψ →
    (∀ v ∈ Q, (∀ k, v ∉ placesOver H.E (H.g k)) ∧ v ∉ placesOver H.E (if l = H.pde then H.pde' else H.pde)) →
    (C.mu0 j).ValuesIn 0 ε → C.eta.ValuesIn (1 / 2) ε → (delAt H C l).ValuesIn 0 ε → ψ.ValuesIn 0 ε →
    ∃ (chi : ℕ → (G H.E Ω →* Oˣ)) (psiL : G H.E Ω →* Oˣ),
      (∃ n, IsGal art κ ι (block (C.mu0 j * (delAt H C l * ψ)) C.eta R.r) n (chi 1)) ∧ IsGal art κ ι ψ 0 psiL ∧
      (∀ c, Continuous (fun g => ((chi c g : Oˣ) : O))) ∧
      (∀ c : ℕ, chi c = chi 1 * ((Units.map (algebraMap ℤ_[l] O).toMonoidHom).comp
        (cycZ (F := H.E) (Ω := Ω) l)) ^ (-((c : ℤ) - 1))) ∧
      (∀ v ∈ Q, ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∃ g ∈ Ine (F := H.E) A, chi 1 g ≠ 1) ∧
      (∀ g, ∃ n : ℕ, psiL g ^ (l ^ n) = 1) ∧ IsOpen (psiL.ker : Set (G H.E Ω)) ∧ AntiHom cc psiL ∧
      RamExactly psiL ↑Q ∧
      (∀ v, v ∈ placesOver H.E l → ∀ A : ValuationSubring Ω, IsPlaceOver A v → ∀ σ ∈ Dec (F := H.E) A, psiL σ = 1) ∧
      ∀ w, w ∉ placesOver H.E l → (∀ k, w ∉ placesOver H.E (H.g k)) →
        w ∉ placesOver H.E (if l = H.pde then H.pde' else H.pde) → w ∉ Q →
        (C.mu0 j * (delAt H C l * ψ) * C.eta⁻¹).UnrAt w ∧
        ∀ (B : ValuationSubring Ω) (σ : G H.E Ω), IsPlaceOver (F := H.E) B w → IsFrob (F := H.E) B (normV w) σ →
          (((C.mu0 j * (delAt H C l * ψ) * C.eta⁻¹).val w)⁻¹ : ℂˣ).1 *
              ((normV w : ℕ) : ℂ) ^ (((((R.t : ℝ) - 1) / 2 + (1 - (R.nV : ℝ)) / 2 : ℝ)) : ℂ) =
            ι (κ (algebraMap O (FractionRing O) ((chi 1 σ : Oˣ) : O)))
def LocalisationTwistCharacterCompat : Prop :=
  ∀ (l₀ : ℕ) [Fact l₀.Prime] (O₀ : Type) [CommRing O₀] [IsDomain O₀] [IsDiscreteValuationRing O₀] [Algebra ℤ_[l₀] O₀]
    [Module.Finite ℤ_[l₀] O₀] [TopologicalSpace O₀] [IsTopologicalRing O₀], IsAdic (IsLocalRing.maximalIdeal O₀) →
    ∀ (κ₀ : FractionRing O₀ →+* Qbar l₀),
    (∀ z : ℤ_[l₀], κ₀ (algebraMap O₀ (FractionRing O₀) (algebraMap ℤ_[l₀] O₀ z)) = algebraMap ℚ_[l₀] (Qbar l₀) (z : ℚ_[l₀])) →
    ∀ (ι₀ : Qbar l₀ ≃+* ℂ),
    ∀ (l : ℕ) [Fact l.Prime] (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra ℤ_[l] O]
    [Module.Finite ℤ_[l] O] [TopologicalSpace O] [IsTopologicalRing O], IsAdic (IsLocalRing.maximalIdeal O) →
    ∀ (κ : FractionRing O →+* Qbar l),
    (∀ z : ℤ_[l], κ (algebraMap O (FractionRing O) (algebraMap ℤ_[l] O z)) = algebraMap ℚ_[l] (Qbar l) (z : ℚ_[l])) →
    ∀ (ι : Qbar l ≃+* ℂ),
    l₀ = l → ∀ (K : Type) [Field K] (ε : K →+* ℂ) (f₀ : K →+* FractionRing O₀) (f : K →+* FractionRing O),
    (∀ x, ι₀ (κ₀ (f₀ x)) = ε x) → (∀ x, ι (κ (f x)) = ε x) → ∀ t : O₀ →+* O,
    (∀ (x : K) (y : O₀), algebraMap O₀ (FractionRing O₀) y = f₀ x → f x = algebraMap O (FractionRing O) (t y)) →
    ∀ (j : Fin R.m) (ψ : HChar H.E), (C.mu0 j).ValuesIn 0 ε → C.eta.ValuesIn (1 / 2) ε → (delAt H C l₀).ValuesIn 0 ε →
    ∀ (n₀ n n' : (H.E →+* ℂ) → ℤ) (chi1 : G H.E Ω →* O₀ˣ) (chi psiL : G H.E Ω →* Oˣ),
    IsGal art κ₀ ι₀ (block (C.mu0 j * delAt H C l₀) C.eta R.r) n₀ chi1 →
    IsGal art κ ι (block (C.mu0 j * (delAt H C l * ψ)) C.eta R.r) n chi → IsGal art κ ι ψ n' psiL →
    chi = (Units.map t.toMonoidHom).comp chi1 * psiL
def TameInertiaGeneratorCharacterSpec : Prop :=
  ∀ (k : Fin 2) (w : PlE H), C.P.Div k w → ∀ A : ValuationSubring Ω, IsPlaceOver A w → ∀ tg : G H.E Ω, TameGenAt A tg →
    ∀ teich : Fb (H.g k) (H.g_prime k) →* ℂ, (∀ x y, x ≠ 0 → y ≠ 0 → teich x = teich y → x = y) →
    haveI : Fact (H.g k).Prime := ⟨H.g_prime k⟩
    ∃ γ : (ZMod (H.g k))ˣ, Subgroup.zpowers γ = ⊤ ∧
      ∀ (l : ℕ) [Fact l.Prime], l ≠ H.g k → ∀ (O : Type) [CommRing O] [IsDomain O] [TopologicalSpace O]
        (κ : FractionRing O →+* Qbar l) (ι : Qbar l ≃+* ℂ) (j : Fin R.m) (ξ : HChar H.E), ξ.UnrAt w →
        ∀ (n : (H.E →+* ℂ) → ℤ) (chi : G H.E Ω →* Oˣ), IsGal art κ ι (block (C.mu0 j * ξ) C.eta R.r) n chi →
        ι (κ (algebraMap O (FractionRing O) ((chi tg : Oˣ) : O))) =
          teich (algebraMap (ZMod (H.g k)) (Formalism.CyclotomicNorms.Fbar (H.g k))
            (((γ ^ (2 * (j.1 + 1)))⁻¹ : (ZMod (H.g k))ˣ) : ZMod (H.g k)))
end Statements
section Host
variable {R : Ranks} {H : Formalism.BasicNotions.Host R} {Ω : Type} [Field Ω] [Algebra H.E Ω] {cc : Ω ≃+* Ω}
  {e : Fin R.m → R.Psi → ℚ} (C : GlobalTheory.Mem.Chr.HFrame H e) {art : Ideles H.E →* Gab H.E Ω}
variable [IsAlgClosure H.E Ω]
end Host
end GlobalTheory.GalChar
end


