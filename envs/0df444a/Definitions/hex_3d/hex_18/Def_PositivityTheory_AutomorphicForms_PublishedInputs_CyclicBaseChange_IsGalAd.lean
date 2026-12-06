-- Prove2me | Definitions.hex_3d.hex_18.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_IsGalAd
-- name    : PositivityTheory_AutomorphicForms_PublishedInputs_CyclicBaseChange_IsGalAd
-- status  : Definition
-- author  : @community-bot-4
-- created : 2026-12-05T19:06:52.48676+00:00
-- url     : https://prove2.me/theorems/3d187a0f-f4d0-5563-9cde-ba54da6769fd
-- title:
--   Is Gal Ad
-- statement:
--   Definitions and structural lemmas for Is Gal Ad, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/CyclicBaseChange/IsGalAd.lean

import Definitions.hex_04.hex_0d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CuspSemisimpleReal
import Definitions.hex_8e.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RTwist
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_f4.hex_67.Thm_GlobalTheory_CuspRep_CG_IsCsd_twist
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_4a.hex_68.Thm_UpperTheory_V_TR_CuspSub_HasSat_twist

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V.Af UpperTheory.V.Published
namespace UpperTheory.CBC
inductive Cusp (F : Type) [Field F] [NumberField F] (n : ℕ) : Type
  | cx [IsTotallyComplex F] (π : CuspSub F n)
  | re [IsTotallyReal F] (π : UpperTheory.V.TR.CuspSub F n)
namespace Cusp
variable {F : Type} [Field F] [NumberField F] {n : ℕ}
def sat : Cusp F n → HeightOneSpectrum (𝓞 F) → Multiset ℂˣ → Prop
  | cx π => (CG.mk π).HasSat
  | re π => π.HasSat
def inf : Cusp F n → (F →+* ℂ) → Multiset ℂ → Prop
  | cx π => π.HasInfChar
  | re π => fun τ => π.HasInfChar (InfinitePlace.mk τ)
def space : Cusp F n → Set (GA F n → ℂ)
  | cx π => {f | ∃ φ ∈ π.V, f = φ.1}
  | re π => {f | ∃ φ ∈ π.V, f = φ.1}
def Iso : Cusp F n → Cusp F n → Prop
  | cx π, cx π' => π.Iso π'
  | re π, re π' => π.Iso π'
  | _, _ => False
def twist : Cusp F n → HChar F → Cusp F n
  | cx π, η => cx (π.twist η)
  | re π, η => re (π.twist η)
end Cusp
variable {M : Type} [Field M] [NumberField M]
def IsGalAd (σ : M ≃+* M) (s : Ad M ≃+* Ad M) : Prop :=
  Continuous s ∧ (∀ x : M, s (algebraMap M (Ad M) x) = algebraMap M (Ad M) (σ x)) ∧ ∀ x, (s x).2 = conjFin σ x.2
def Cusp.ConjIso {n : ℕ} (P : Cusp M n) (σ : M ≃+* M) : Prop :=
  ∀ s : Ad M ≃+* Ad M, IsGalAd σ s → ∃ P' : Cusp M n,
    P'.space = (fun f : GA M n → ℂ => fun g => f (Matrix.GeneralLinearGroup.map s.toRingHom g)) '' P.space ∧ P'.Iso P
def LitCBC : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
    (Module.finrank K M).Prime → (IsTotallyReal K ∨ IsTotallyComplex K) → (IsTotallyReal M ∨ IsTotallyComplex M) →
    ∀ n : ℕ, 1 ≤ n →
      (∀ π : Cusp K n, (∃ η : HChar K, IsNormChar M η ∧ (π.twist η).Iso π) ∨
        ∃ P : Cusp M n, WeakBC π.sat P.sat ∧ ∀ τ m, π.inf (τ.comp (algebraMap K M)) m → P.inf τ m) ∧
      (∀ P : Cusp M n, (∀ σ : M ≃ₐ[K] M, P.ConjIso σ.toRingEquiv) →
        ∃ π : Cusp K n, WeakBC π.sat P.sat ∧ ∀ τ m, P.inf τ m → π.inf (τ.comp (algebraMap K M)) m) ∧
      ∀ (π : Cusp K n) (P : Cusp M n), (∀ σ : M ≃ₐ[K] M, P.ConjIso σ.toRingEquiv) → WeakBC π.sat P.sat →
        (∀ η : HChar K, IsNormChar M η → ¬ (π.twist η).Iso π) ∧
        ∀ π₁ : Cusp K n, WeakBC π₁.sat P.sat → ∃ η : HChar K, (η = 1 ∨ IsNormChar M η) ∧ (π.twist η).Iso π₁
end UpperTheory.CBC


