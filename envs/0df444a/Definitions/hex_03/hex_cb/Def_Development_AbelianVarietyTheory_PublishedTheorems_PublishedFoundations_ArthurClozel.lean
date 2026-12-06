-- Prove2me | Definitions.hex_03.hex_cb.Def_Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ArthurClozel
-- name    : Development_AbelianVarietyTheory_PublishedTheorems_PublishedFoundations_ArthurClozel
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-12-05T17:48:46.525124+00:00
-- url     : https://prove2.me/theorems/03cb207d-7da9-5b6d-821e-57d2d561fa68
-- title:
--   Arthur Clozel
-- statement:
--   Definitions and structural lemmas for Arthur Clozel, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/PublishedFoundations/ArthurClozel.lean

import Mathlib
import Definitions.hex_9c.hex_16.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PublishedTheorems_CyclicBaseChangeC
import Definitions.hex_f6.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsCuspL
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_38.hex_69.Thm_GlobalTheory_AdelicU_IsModerate_comp
import Theorems.hex_69.hex_73.Thm_GlobalTheory_CuspRep_CG_IsLoc_loc
import Theorems.hex_1d.hex_91.Thm_GlobalTheory_FrobInj_sat
import Theorems.hex_10.hex_27.Thm_GlobalTheory_IsSaturatedSubmodule_inf
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Polynomial
open GlobalTheory.CuspRep GlobalTheory.WeilDeligne GlobalTheory.Pst GlobalTheory.LocLanglands GlobalTheory.HeckeGal GlobalTheory.LocGL GlobalTheory.GalOfCusp GlobalTheory.UnitaryBC UpperTheory.V.Af
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open UpperTheory.V.Published
namespace UpperTheory.V.Wt
def ArthurClozel : Prop :=
  ∀ (K M : Type) [Field K] [NumberField K] [Field M] [NumberField M] [Algebra K M] [IsGalois K M],
    (Module.finrank K M).Prime → (IsTotallyReal K ∨ IsTotallyComplex K) → (IsTotallyReal M ∨ IsTotallyComplex M) →
    ∀ n : ℕ, 1 ≤ n →
      (∀ sat inf loc, IsCuspL (F := K) n sat inf loc → (∃ η : HChar K, IsNormChar M η ∧ SelfTw sat η) ∨
        ∃ sat' inf' loc', IsCuspL (F := M) n sat' inf' loc' ∧ WeakBC sat sat' ∧ (∀ τ m, inf (τ.comp (algebraMap K M)) m → inf' τ m) ∧
          ∀ (v : HeightOneSpectrum (𝓞 K)) (w : HeightOneSpectrum (𝓞 M)) (i : v.adicCompletion K ≃+* w.adicCompletion M),
            Continuous i → (∀ x : K, i (algebraMap K _ x) = algebraMap M _ (algebraMap K M x)) →
            ∀ σ σ', loc v σ → loc' w σ' →
              ∃ e : σ.V ≃ₗ[ℂ] σ'.V, ∀ g x, e (σ.ρ g x) = σ'.ρ (Matrix.GeneralLinearGroup.map i.toRingHom g) (e x)) ∧
      (∀ sat' inf', Af.IsCusp (F := M) n sat' inf' →
        (∀ᶠ w : HeightOneSpectrum (𝓞 M) in Filter.cofinite, ∀ w' : HeightOneSpectrum (𝓞 M), w'.under (𝓞 K) = w.under (𝓞 K) →
          ∃ B, sat' w B ∧ sat' w' B) →
        ∃ sat inf, Af.IsCusp (F := K) n sat inf ∧ WeakBC sat sat' ∧ ∀ τ m, inf' τ m → inf (τ.comp (algebraMap K M)) m) ∧
      (∀ sat inf sat' inf', Af.IsCusp (F := K) n sat inf → Af.IsCusp (F := M) n sat' inf' → WeakBC sat sat' →
        (∀ η : HChar K, IsNormChar M η → ¬ SelfTw sat η) ∧
        ∀ sat₁ inf₁, Af.IsCusp (F := K) n sat₁ inf₁ → WeakBC sat₁ sat' → ∃ η : HChar K, (η = 1 ∨ IsNormChar M η) ∧
          ∀ᶠ v : HeightOneSpectrum (𝓞 K) in Filter.cofinite, η.UnrAt v ∧ ∃ B, sat v B ∧ sat₁ v (B.map (· * η.val v))) ∧
      (∀ sat' inf', Af.IsCusp (F := M) n sat' inf' →
        ¬ (∀ᶠ w : HeightOneSpectrum (𝓞 M) in Filter.cofinite, ∀ w' : HeightOneSpectrum (𝓞 M), w'.under (𝓞 K) = w.under (𝓞 K) →
          ∃ B, sat' w B ∧ sat' w' B) →
        ∃ sat inf, Af.IsCusp (F := K) (Module.finrank K M * n) sat inf ∧ (∃ η : HChar K, IsNormChar M η ∧ SelfTw sat η) ∧
          WeakBC sat (fun w B => ∃ B' : (M ≃ₐ[K] M) → Multiset ℂˣ,
            (∀ s : M ≃ₐ[K] M, sat' (GlobalTheory.CuspRep.conjSrc (s : M ≃+* M) w) (B' s)) ∧ B = ∑ᶠ s, B' s) ∧
          ∀ (τ : K →+* ℂ) (m' : (M →+* ℂ) → Multiset ℂ), (∀ τ' : M →+* ℂ, τ'.comp (algebraMap K M) = τ → inf' τ' (m' τ')) →
            inf τ (∑ᶠ (τ' : M →+* ℂ) (_ : τ'.comp (algebraMap K M) = τ), m' τ'))
end UpperTheory.V.Wt


