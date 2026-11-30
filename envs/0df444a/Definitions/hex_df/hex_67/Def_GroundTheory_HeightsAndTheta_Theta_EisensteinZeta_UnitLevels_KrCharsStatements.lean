-- Prove2me | Definitions.hex_df.hex_67.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
-- name    : GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrCharsStatements
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-11-29T17:43:06.706801+00:00
-- url     : https://prove2.me/theorems/df672c52-b6da-5ff5-a6e8-5a6844f7c2a9
-- title:
--   Kr Chars Statements
-- statement:
--   Definitions and structural lemmas for Kr Chars Statements, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Theta/EisensteinZeta/UnitLevels/KrCharsStatements.lean

import Mathlib
import Definitions.hex_c3.hex_57.Def_GroundTheory_GlobalFields_TateThesis_HeckeChar
import Definitions.hex_39.hex_95.Def_GroundTheory_GlobalFields_IdeleGroups_IdeleNorms_BaseChange
import Definitions.hex_c8.hex_1b.Def_GroundTheory_GlobalFields_IdeleGroups_GaloisOnAdeles_Places
import Definitions.hex_f7.hex_25.Def_GroundTheory_HeightsAndTheta_Theta_EisensteinZeta_UnitLevels_KrFieldExample
import Theorems.hex_f0.hex_d0.Thm_GroundTheory_Global_AdeleBaseChange_finiteAdeleMap_apply
import Theorems.hex_0e.hex_83.Thm_GroundTheory_Global_AdeleBaseChange_finiteTensorHomeomorph_apply
import Theorems.hex_c5.hex_f3.Thm_GroundTheory_Global_HeckeCharacter_toIdele_diagonal
import Theorems.hex_4c.hex_17.Thm_GroundTheory_Global_IdeleGroup_coe_finiteComponent
import Theorems.hex_00.hex_9b.Thm_GroundTheory_Global_IdeleGroup_coe_finiteEmbedding
import Theorems.hex_16.hex_4a.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj
import Theorems.hex_04.hex_92.Thm_GroundTheory_Global_IdeleGroup_coe_finiteProj_diagonal
import Theorems.hex_4e.hex_63.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteEmbedding
import Theorems.hex_f3.hex_08.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj
import Theorems.hex_cb.hex_99.Thm_GroundTheory_Global_IdeleGroup_coe_infiniteProj_diagonal
import Theorems.hex_a4.hex_30.Thm_GroundTheory_Global_IdeleGroup_finiteAdeleSingle_apply_self
import Theorems.hex_68.hex_95.Thm_GroundTheory_Global_IdeleGroup_finiteComponent_finiteUnitsSingle
import Theorems.hex_01.hex_52.Thm_GroundTheory_Global_IdeleGroup_finiteProj_finiteEmbedding
import Theorems.hex_75.hex_53.Thm_GroundTheory_Global_IdeleGroup_finiteUnitsEquiv_apply
import Theorems.hex_c6.hex_e8.Thm_GroundTheory_Global_IdeleGroup_infiniteProj_infiniteEmbedding
import Theorems.hex_df.hex_db.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_fst
import Theorems.hex_13.hex_87.Thm_GroundTheory_Global_IdeleGroup_prodRestrictedEquiv_apply_snd
import Theorems.hex_2c.hex_27.Thm_GroundTheory_Global_IdeleGroup_toFinite_ofFinite
import Theorems.hex_be.hex_54.Thm_GroundTheory_Global_IdeleGroup_toInfinite_ofFinite
import Theorems.hex_cb.hex_5c.Thm_GroundTheory_Global_InfinitePlace_infiniteAdeleRingMap_apply
import Theorems.hex_de.hex_95.Thm_GroundTheory_Global_InfinitePlace_piPlacesOverEquiv_apply
import Theorems.hex_3f.hex_a2.Thm_GroundTheory_Global_InfinitePlace_tensorInfiniteAdeleRingHomeomorph_apply
import Theorems.hex_58.hex_1c.Thm_GroundTheory_Global_RestrictedProduct_continuousUnitsEquiv_apply
import Theorems.hex_c6.hex_ff.Thm_GroundTheory_Global_SemiLocal_tensorHomeomorph_apply
import Theorems.hex_d9.hex_97.Thm_GroundTheory_Global_ideleClassEquiv_ideleClassMap
import Theorems.hex_91.hex_d9.Thm_GroundTheory_Global_ideleClassEquiv_mk
import Theorems.hex_f8.hex_99.Thm_GroundTheory_Global_ideleClassEquiv_refl
import Theorems.hex_22.hex_ce.Thm_GroundTheory_Global_ideleClassMap_mk
import Theorems.hex_2c.hex_7d.Thm_GroundTheory_Global_ideleClassNorm_ideleClassEquiv
import Theorems.hex_35.hex_84.Thm_GroundTheory_Global_ideleClassNorm_mk
import Theorems.hex_8b.hex_8c.Thm_GroundTheory_Global_ideleClassNorm_smul
import Theorems.hex_5b.hex_a7.Thm_GroundTheory_Global_ideleEquiv_ideleEmbedding
import Theorems.hex_50.hex_db.Thm_GroundTheory_Global_ideleNorm_ideleEquiv
import Theorems.hex_24.hex_cb.Thm_GroundTheory_Global_mem_unitsLevel
import Theorems.hex_62.hex_08.Thm_GroundTheory_Global_residueFieldEquiv_mk
import Theorems.hex_43.hex_6f.Thm_GroundTheory_Global_smul_ideleClassMap
import Theorems.hex_f3.hex_0b.Thm_GroundTheory_Global_smul_mk
import Theorems.hex_37.hex_e8.Thm_P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteAdeleMap_apply
attribute [local simp] GroundTheory.Global.AdeleBaseChange.finiteTensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.HeckeCharacter.toIdele_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteComponent
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_finiteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj
attribute [local simp] GroundTheory.Global.IdeleGroup.coe_infiniteProj_diagonal
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteAdeleSingle_apply_self
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteComponent_finiteUnitsSingle
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteProj_finiteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.finiteUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.IdeleGroup.infiniteProj_infiniteEmbedding
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_fst
attribute [local simp] GroundTheory.Global.IdeleGroup.prodRestrictedEquiv_apply_snd
attribute [local simp] GroundTheory.Global.IdeleGroup.toFinite_ofFinite
attribute [local simp] GroundTheory.Global.IdeleGroup.toInfinite_ofFinite
attribute [local simp] GroundTheory.Global.InfinitePlace.infiniteAdeleRingMap_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.piPlacesOverEquiv_apply
attribute [local simp] GroundTheory.Global.InfinitePlace.tensorInfiniteAdeleRingHomeomorph_apply
attribute [local simp] GroundTheory.Global.RestrictedProduct.continuousUnitsEquiv_apply
attribute [local simp] GroundTheory.Global.SemiLocal.tensorHomeomorph_apply
attribute [local simp] GroundTheory.Global.ideleClassEquiv_ideleClassMap
attribute [local simp] GroundTheory.Global.ideleClassEquiv_mk
attribute [local simp] GroundTheory.Global.ideleClassEquiv_refl
attribute [local simp] GroundTheory.Global.ideleClassMap_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_ideleClassEquiv
attribute [local simp] GroundTheory.Global.ideleClassNorm_mk
attribute [local simp] GroundTheory.Global.ideleClassNorm_smul
attribute [local simp] GroundTheory.Global.ideleEquiv_ideleEmbedding
attribute [local simp] GroundTheory.Global.ideleNorm_ideleEquiv
attribute [local simp] GroundTheory.Global.residueFieldEquiv_mk
attribute [local simp] GroundTheory.Global.smul_ideleClassMap
attribute [local simp] GroundTheory.Global.smul_mk
attribute [local simp] P2M_GroundTheory_Global_SemiLocal_tensorEquiv__tmul_7bea2d8929c7


set_option autoImplicit false
noncomputable section
namespace GroundTheory.Heights₂.Theta
open NumberField NumberField.InfinitePlace IsDedekindDomain ComplexConjugate
open GroundTheory.Global GroundTheory.Global.AdeleBaseChange
open scoped NumberField.AdeleRing nonZeroDivisors
section Objects
variable (F E : Type*) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
def IsCMQuadratic : Prop :=
  IsTotallyReal F ∧ IsTotallyComplex E ∧ Module.finrank F E = 2
def RootsOfUnityArePlusMinusOne : Prop :=
  ∀ ζ : Eˣ, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) → ζ = 1 ∨ ζ = -1
variable {F E}
def IsCMType (Ψ : Finset (E →+* ℂ)) : Prop :=
  ∀ σ : E →+* ℂ, σ ∈ Ψ ↔ ComplexEmbedding.conjugate σ ∉ Ψ
open Classical in

def extAt (τ : E →+* ℂ) : (InfinitePlace.mk τ).Completion →+* ℂ :=
  if (InfinitePlace.mk τ).embedding = τ then Completion.extensionEmbedding (InfinitePlace.mk τ)
  else (starRingEnd ℂ).comp (Completion.extensionEmbedding (InfinitePlace.mk τ))
def HasAngularType (χ : HeckeCharacter E) (τ : E →+* ℂ) (k : ℤ) : Prop :=
  ∀ z : ((InfinitePlace.mk τ).Completion)ˣ,
    ((χ.infiniteComponent (InfinitePlace.mk τ) z : Circle) : ℂ) =
      (extAt τ (z : (InfinitePlace.mk τ).Completion) /
        (‖extAt τ (z : (InfinitePlace.mk τ).Completion)‖ : ℂ)) ^ k
def HasQuotientType (χ : HeckeCharacter E) (τ : E →+* ℂ) (e : ℤ) : Prop :=
  ∀ z : ((InfinitePlace.mk τ).Completion)ˣ,
    ((χ.infiniteComponent (InfinitePlace.mk τ) z : Circle) : ℂ) =
      (extAt τ (z : (InfinitePlace.mk τ).Completion) /
        conj (extAt τ (z : (InfinitePlace.mk τ).Completion))) ^ (-e)
def IsUnramifiedAt (χ : HeckeCharacter E) (w : HeightOneSpectrum (𝓞 E)) : Prop :=
  ∀ a ∈ unitsLevel (K := E) w 0, χ.localComponent w a = 1
variable (F) in

def IsTrivialOnBase (χ : HeckeCharacter E) : Prop :=
  ∀ x : IdeleClassGroup F, χ (ideleClassMap F E x) = 1
variable (E) in

def IsQuadraticCharacterOf (η : HeckeCharacter F) : Prop :=
  ∀ x : IdeleClassGroup F, η x = 1 ↔ x ∈ (ideleClassNorm F E).range
def conjPlace (c : E ≃ₐ[F] E) (w : HeightOneSpectrum (𝓞 E)) : HeightOneSpectrum (𝓞 E) :=
  comapPrime (c : E ≃+* E) w
def IsSplitSelection (c : E ≃ₐ[F] E) (S : Finset (HeightOneSpectrum (𝓞 E))) : Prop :=
  ∀ w ∈ S, conjPlace c w ≠ w ∧ conjPlace c w ∉ S
def unitAt (w : HeightOneSpectrum (𝓞 E)) (x : Eˣ) : (w.adicCompletion E)ˣ :=
  Units.map (algebraMap E (w.adicCompletion E)).toMonoidHom x
theorem mem_unitsLevel_zero_of_valued_eq_one {w : HeightOneSpectrum (𝓞 E)}
    {x : (w.adicCompletion E)ˣ} (hx : Valued.v (x : w.adicCompletion E) = 1) :
    x ∈ unitsLevel (K := E) w 0 := by
  refine mem_unitsLevel.2 ⟨hx, ?_⟩
  calc Valued.v ((x : w.adicCompletion E) - 1)
      ≤ max (Valued.v (x : w.adicCompletion E)) (Valued.v (1 : w.adicCompletion E)) :=
        Valuation.map_sub _ _ _
    _ = _ := by simp [hx]
def negOneAt (w : HeightOneSpectrum (𝓞 E)) : unitsLevel (K := E) w 0 :=
  ⟨-1, mem_unitsLevel_zero_of_valued_eq_one (by simp)⟩
theorem unitAt_mem_of_pow_eq_one (w : HeightOneSpectrum (𝓞 E)) {ζ : Eˣ}
    (hζ : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) : unitAt w ζ ∈ unitsLevel (K := E) w 0 := by
  obtain ⟨n, hn, h⟩ := hζ
  apply mem_unitsLevel_zero_of_valued_eq_one
  have hζn : unitAt w ζ ^ n = 1 := by
    simp only [unitAt, ← map_pow, h, map_one]
  have hpow : Valued.v (unitAt w ζ : w.adicCompletion E) ^ n = 1 := by
    rw [← map_pow, ← Units.val_pow_eq_pow_val, hζn, Units.val_one, map_one]
  have h0 : Valued.v (unitAt w ζ : w.adicCompletion E) ≠ 0 := by simp
  rcases lt_trichotomy (Valued.v (unitAt w ζ : w.adicCompletion E)) 1 with hl | he | hg
  · exact absurd hpow (pow_lt_one₀ zero_le hl hn.ne').ne
  · exact he
  · exact absurd hpow (one_lt_pow₀ hg hn.ne').ne'
def rootAt (w : HeightOneSpectrum (𝓞 E)) {ζ : Eˣ} (hζ : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) :
    unitsLevel (K := E) w 0 :=
  ⟨unitAt w ζ, unitAt_mem_of_pow_eq_one w hζ⟩
variable (F) in

def IsSplitTypeCharacter (c : E ≃ₐ[F] E) (Ψ : Finset (E →+* ℂ))
    (S : Finset (HeightOneSpectrum (𝓞 E)))
    (θ : (w : HeightOneSpectrum (𝓞 E)) → unitsLevel (K := E) w 0 →ₜ* Circle)
    (e : (E →+* ℂ) → ℤ) (μ : HeckeCharacter E) : Prop :=
  IsTrivialOnBase F μ ∧ (∀ τ ∈ Ψ, HasQuotientType μ τ (e τ)) ∧
    (∀ w, w ∉ S → conjPlace c w ∉ S → IsUnramifiedAt μ w) ∧
    ∀ w ∈ S, ∀ a : unitsLevel (K := E) w 0, μ.localComponent w a = θ w a
variable (F E) in

def UnramifiedAnticyclotomic : Set (HeckeCharacter E) :=
  {χ | IsTrivialOnBase F χ ∧ (∀ (w : InfinitePlace E) (z : (w.Completion)ˣ), χ.infiniteComponent w z = 1) ∧
    ∀ w, IsUnramifiedAt χ w}
end Objects
section Ties
variable {F E : Type*} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
variable (E) in

def embeddingImage : Finset (E →+* ℂ) :=
  open Classical in Finset.univ.image fun w : InfinitePlace E ↦ w.embedding
end Ties
section Statements
def SplitCharacterExistence.Statement : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (c : E ≃ₐ[F] E) (Ψ : Finset (E →+* ℂ)),
    IsCMQuadratic F E → c ≠ 1 → IsUnramifiedAtFinitePlaces F E →
    RootsOfUnityArePlusMinusOne E → Even (Module.finrank ℚ F) → IsCMType Ψ →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 E))), IsSplitSelection c S →
    ∀ (θ : (w : HeightOneSpectrum (𝓞 E)) → unitsLevel (K := E) w 0 →ₜ* Circle),
      (∀ w ∈ S, ∃ n : ℕ, 0 < n ∧ ∀ a, θ w a ^ n = 1) →
    ∀ (e : (E →+* ℂ) → ℤ),
      (∃ μ : HeckeCharacter E, IsSplitTypeCharacter F c Ψ S θ e μ) ↔
        (-1 : ℂ) ^ (∑ τ ∈ Ψ, e τ) * ∏ w ∈ S, ((θ w (negOneAt w) : Circle) : ℂ) = 1
def SplitCharacterDifference.Statement : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (c : E ≃ₐ[F] E) (Ψ : Finset (E →+* ℂ)),
    IsCMQuadratic F E → c ≠ 1 → IsUnramifiedAtFinitePlaces F E →
    RootsOfUnityArePlusMinusOne E → Even (Module.finrank ℚ F) → IsCMType Ψ →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 E))), IsSplitSelection c S →
    ∀ (θ : (w : HeightOneSpectrum (𝓞 E)) → unitsLevel (K := E) w 0 →ₜ* Circle),
      (∀ w ∈ S, ∃ n : ℕ, 0 < n ∧ ∀ a, θ w a ^ n = 1) →
    ∀ (e : (E →+* ℂ) → ℤ),
      (UnramifiedAnticyclotomic F E).Finite ∧
      ∀ μ₁ μ₂ : HeckeCharacter E, IsSplitTypeCharacter F c Ψ S θ e μ₁ →
        IsSplitTypeCharacter F c Ψ S θ e μ₂ → μ₁ / μ₂ ∈ UnramifiedAnticyclotomic F E
def SplitCharacterExistenceRoots.Statement : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (c : E ≃ₐ[F] E) (Ψ : Finset (E →+* ℂ)),
    IsCMQuadratic F E → c ≠ 1 → IsUnramifiedAtFinitePlaces F E → IsCMType Ψ →
    ∀ (S : Finset (HeightOneSpectrum (𝓞 E))), IsSplitSelection c S →
    ∀ (θ : (w : HeightOneSpectrum (𝓞 E)) → unitsLevel (K := E) w 0 →ₜ* Circle)
      (e : (E →+* ℂ) → ℤ),
      (∃ μ : HeckeCharacter E, IsSplitTypeCharacter F c Ψ S θ e μ) ↔
        ∀ (ζ : Eˣ) (hζ : ∃ n : ℕ, 0 < n ∧ ζ ^ n = 1),
          (∏ τ ∈ Ψ, (τ (ζ : E)) ^ (-e τ)) * ∏ w ∈ S, ((θ w (rootAt w hζ) : Circle) : ℂ) = 1
def EtaTildeExistence.Statement : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (c : E ≃ₐ[F] E) (Ψ : Finset (E →+* ℂ)) (η : HeckeCharacter F),
    IsCMQuadratic F E → c ≠ 1 → IsUnramifiedAtFinitePlaces F E →
    RootsOfUnityArePlusMinusOne E → Even (Module.finrank ℚ F) → IsCMType Ψ →
    IsQuadraticCharacterOf E η →
    ∀ (n : (E →+* ℂ) → ℤ), (∀ τ ∈ Ψ, Odd (n τ)) →
    ∀ (d : ℕ) (δ : 𝓞 E), 0 < d → δ ^ 2 = -(d : 𝓞 E) →
    ∀ (𝔞 : Ideal (𝓞 F)), Ideal.span {δ} = 𝔞.map (algebraMap (𝓞 F) (𝓞 E)) →
    ∀ (a : IdeleGroup F), IdeleGroup.toInfinite F a = 1 →
      ((IdeleGroup.toFractionalIdeal a : FractionalIdeal (𝓞 F)⁰ F) = (𝔞 : FractionalIdeal (𝓞 F)⁰ F)) →
      ((∃ η' : HeckeCharacter E, (∀ w, IsUnramifiedAt η' w) ∧
          (∀ x : IdeleClassGroup F, η' (ideleClassMap F E x) = η x) ∧
          ∀ τ ∈ Ψ, HasAngularType η' τ (n τ)) ↔
        ((η (IdeleClassGroup.mk F a) : ℂ) *
          ∏ τ ∈ Ψ, (τ (δ : E) / (‖τ (δ : E)‖ : ℂ)) ^ n τ = 1))
def TameCharactersDistinct.Statement : Prop :=
  ∀ (g m : ℕ), g.Prime → 1 ≤ m → (4 * m * (g : ℝ) ^ ((1 : ℝ) / 4) < (g : ℝ) - 1) →
    ∀ ω : (ZMod g)ˣ →* ℂˣ, orderOf ω = g - 1 →
      (∀ k k' : ℤ, |k| ≤ m → |k'| ≤ m → ω ^ (2 * k) = ω ^ (2 * k') → k = k') ∧
      ∀ j : ℤ, (ω ^ (2 * j)) (-1) = 1
def FrameCharactersEven.Statement : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (c : E ≃ₐ[F] E) (Ψ : Finset (E →+* ℂ)) (η : HeckeCharacter F),
    IsCMQuadratic F E → c ≠ 1 → IsUnramifiedAtFinitePlaces F E → IsCMType Ψ →
    IsQuadraticCharacterOf E η →
    ∀ (a a' : ℕ) (κ : (E →+* ℂ) → ℤ), Even a → Even a' →
      ((∃ α β : HeckeCharacter E, (∀ w, IsUnramifiedAt α w) ∧ (∀ w, IsUnramifiedAt β w) ∧
          (∀ x : IdeleClassGroup F, α (ideleClassMap F E x) = η x ^ a') ∧
          (∀ x : IdeleClassGroup F, β (ideleClassMap F E x) = η x ^ a) ∧
          ∀ τ ∈ Ψ, HasAngularType (α / β) τ (-κ τ)) ↔
        (∀ τ ∈ Ψ, Even (κ τ)) ∧
          ∀ ζ : Eˣ, (∃ n : ℕ, 0 < n ∧ ζ ^ n = 1) → ∏ τ ∈ Ψ, (τ (ζ : E)) ^ (κ τ / 2) = 1)
end Statements
end GroundTheory.Heights₂.Theta


