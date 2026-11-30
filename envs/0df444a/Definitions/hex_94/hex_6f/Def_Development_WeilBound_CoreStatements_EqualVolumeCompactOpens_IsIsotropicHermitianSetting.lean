-- Prove2me | Definitions.hex_94.hex_6f.Def_Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
-- name    : Development_WeilBound_CoreStatements_EqualVolumeCompactOpens_IsIsotropicHermitianSetting
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T10:35:49.631324+00:00
-- url     : https://prove2.me/theorems/946fbfa5-3f80-5058-a0b3-a101fcd570e5
-- title:
--   Is Isotropic Hermitian Setting
-- statement:
--   Definitions and structural lemmas for Is Isotropic Hermitian Setting, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/EqualVolumeCompactOpens/IsIsotropicHermitianSetting.lean

import Definitions.hex_96.hex_6a.Def_Development_AutomorphicSpectrum_Definitions_AdelicLattices_IsSelfDualLat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
namespace PositivityTheory.EqVol
open Matrix NumberField IsDedekindDomain GlobalTheory.CompanionTheory.Ar.Cmp
open scoped TensorProduct
scoped instance topAdf (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] :
    TopologicalSpace (Adf F E) := moduleTopology (FiniteAdeleRing (𝓞 F) F) (Adf F E)
section defs
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {N : ℕ}
def UA (c : E ≃ₐ[F] E) (J : Matrix (Fin N) (Fin N) E) : Subgroup (GL (Fin N) (Adf F E)) :=
  uGrp (sigAd c) (J.map (inclAd F E))
def SUA (c : E ≃ₐ[F] E) (J : Matrix (Fin N) (Fin N) E) : Subgroup (GL (Fin N) (Adf F E)) :=
  suGrp (sigAd c) (J.map (inclAd F E))
def IsCO (c : E ≃ₐ[F] E) (J : Matrix (Fin N) (Fin N) E) (K : Subgroup (GL (Fin N) (Adf F E))) : Prop :=
  K ≤ SUA c J ∧ IsCompact (K : Set (GL (Fin N) (Adf F E))) ∧
    ∃ O : Set (GL (Fin N) (Adf F E)), IsOpen O ∧ O ∩ (SUA c J : Set (GL (Fin N) (Adf F E))) = K
variable (F) in

def diagGL : GL (Fin N) E →* GL (Fin N) (Adf F E) := Matrix.GeneralLinearGroup.map (inclAd F E)
def rat (K : Subgroup (GL (Fin N) (Adf F E))) : Subgroup (GL (Fin N) E) := K.comap (diagGL F)
def IsIsotropicHermitianSetting (c : E ≃ₐ[F] E) (J : Matrix (Fin N) (Fin N) E) : Prop :=
  Module.finrank F E = 2 ∧ c ≠ 1 ∧ Jᵀ = J.map c ∧ IsUnit J.det ∧
    ∃ e : Fin N → E, e ≠ 0 ∧ ∑ i, ∑ j, e i * J i j * c (e j) = 0
def IsLat (Λ : Submodule (𝓞 E) (Fin N → E)) : Prop := Λ.FG ∧ Submodule.span E (Λ : Set (Fin N → E)) = ⊤
def Neat (c : E ≃ₐ[F] E) (𝔞 : Ideal (𝓞 E)) : Prop :=
  ∀ z : 𝓞 E, (z : E) * c (z : E) = 1 → z - 1 ∈ 𝔞 → z = 1
end defs
abbrev conjBy {G : Type} [Group G] (g : G) (H : Subgroup G) : Subgroup G := H.map (MulAut.conj g).toMonoidHom
def EqIdx {G : Type} [Group G] (A B : Subgroup G) : Prop := A.relIndex B = B.relIndex A ∧ A.relIndex B ≠ 0
def TopRing : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E],
    IsTopologicalRing (Adf F E) ∧ T2Space (Adf F E) ∧ ∀ c : E ≃ₐ[F] E, Continuous (sigAd c)
def CoInf : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (c : E ≃ₐ[F] E)
    (J : Matrix (Fin N) (Fin N) E) (K K' : Subgroup (GL (Fin N) (Adf F E))),
    IsCO c J K → IsCO c J K' → IsCO c J (K ⊓ K') ∧ K.relIndex K' ≠ 0
def CoConj : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (c : E ≃ₐ[F] E)
    (J : Matrix (Fin N) (Fin N) E) (K : Subgroup (GL (Fin N) (Adf F E))),
    IsCO c J K → ∀ g ∈ UA c J, IsCO c J (conjBy g K)
def CoSA : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (c : E ≃ₐ[F] E)
    (J : Matrix (Fin N) (Fin N) E) (K : Subgroup (GL (Fin N) (Adf F E))),
    IsIsotropicHermitianSetting c J → IsCO c J K → ∀ s ∈ SUA c J, ∃ γ ∈ suGrp c.toRingHom J, ∃ k ∈ K, s = diagGL F γ * k
def Divisible : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (c : E ≃ₐ[F] E)
    (J : Matrix (Fin N) (Fin N) E), IsIsotropicHermitianSetting c J →
    suGrp c.toRingHom J ≤
      Subgroup.closure {x : GL (Fin N) E | ∀ n : ℕ, 0 < n → ∃ y ∈ suGrp c.toRingHom J, y ^ n = x}
def PowerScalar : Prop :=
  ∀ (R : Type) [CommRing R] (N : ℕ) (σ : R →+* R) (J : Matrix (Fin N) (Fin N) R), IsUnit J.det →
    ∀ g ∈ uGrp σ J, ∃ n : ℕ, 0 < n ∧ ∃ z ∈ uGrp σ J, z ∈ Subgroup.center (GL (Fin N) R) ∧
      ∃ s ∈ suGrp σ J, g ^ n = z * s
def IndexEq : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (c : E ≃ₐ[F] E)
    (J : Matrix (Fin N) (Fin N) E) (K : Subgroup (GL (Fin N) (Adf F E))),
    IsIsotropicHermitianSetting c J → IsCO c J K → ∀ g ∈ UA c J, EqIdx (rat K) (rat (conjBy g K))
def HatCompactOpen : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ)
    (Λ : Submodule (𝓞 E) (Fin N → E)), IsLat Λ →
    IsCompact (hatLat F Λ.toAddSubgroup : Set (Fin N → Adf F E)) ∧
      IsOpen (hatLat F Λ.toAddSubgroup : Set (Fin N → Adf F E))
def CongCompactOpen : Prop :=
  ∀ (R : Type) [CommRing R] [TopologicalSpace R] [IsTopologicalRing R] [T2Space R] (N : ℕ)
    (Λ Λ' : AddSubgroup (Fin N → R)), IsCompact (Λ : Set (Fin N → R)) → IsOpen (Λ : Set (Fin N → R)) →
    IsOpen (Λ' : Set (Fin N → R)) → (∃ u : Rˣ, ∀ i, Pi.single i (u : R) ∈ Λ) →
    IsCompact (congGrp Λ Λ' : Set (GL (Fin N) R)) ∧ IsOpen (congGrp Λ Λ' : Set (GL (Fin N) R))
def LevelCO : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (c : E ≃ₐ[F] E)
    (J : Matrix (Fin N) (Fin N) E) (Λ : Submodule (𝓞 E) (Fin N → E)) (𝔞 : Ideal (𝓞 E)),
    IsLat Λ → 𝔞 ≠ ⊥ → IsCO c J (adLevelGrp c J Λ 𝔞)
def LevelConj : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (c : E ≃ₐ[F] E)
    (J : Matrix (Fin N) (Fin N) E) (Λ Λ' : Submodule (𝓞 E) (Fin N → E)) (𝔞 : Ideal (𝓞 E)),
    ∀ g ∈ UA c J, (∀ x, x ∈ hatLat F Λ.toAddSubgroup ↔
      (g : Matrix (Fin N) (Fin N) (Adf F E)) *ᵥ x ∈ hatLat F Λ'.toAddSubgroup) →
    conjBy g (adLevelGrp c J Λ 𝔞) = adLevelGrp c J Λ' 𝔞
def HatRat : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ)
    (Λ : Submodule (𝓞 E) (Fin N → E)), IsLat Λ →
    ∀ x : Fin N → E, (fun i => inclAd F E (x i)) ∈ hatLat F Λ.toAddSubgroup ↔ x ∈ Λ
def LevelRat : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (c : E ≃ₐ[F] E)
    (J : Matrix (Fin N) (Fin N) E) (Λ : Submodule (𝓞 E) (Fin N → E)) (𝔞 : Ideal (𝓞 E)),
    IsLat Λ → 𝔞 ≠ ⊥ → IsUnit J.det → Neat c 𝔞 → rat (adLevelGrp c J Λ 𝔞) = levelGrp c.toRingHom J Λ 𝔞
def LevelIndexEq : Prop :=
  ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (N : ℕ) (c : E ≃ₐ[F] E)
    (J : Matrix (Fin N) (Fin N) E) (Λ Λ' : Submodule (𝓞 E) (Fin N → E)) (𝔞 : Ideal (𝓞 E)),
    IsIsotropicHermitianSetting c J → IsLat Λ → IsLat Λ' → 𝔞 ≠ ⊥ → Neat c 𝔞 → AdGenus c J Λ Λ' →
    EqIdx (levelGrp c.toRingHom J Λ 𝔞) (levelGrp c.toRingHom J Λ' 𝔞)
end PositivityTheory.EqVol


