-- Prove2me | Definitions.hex_3b.hex_2c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsArtinCond
-- name    : Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsArtinCond
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T06:10:56.31802+00:00
-- url     : https://prove2.me/theorems/3b2cf952-f437-502b-b82e-68c9bfe4cbab
-- title:
--   Is Artin Cond
-- statement:
--   Definitions and structural lemmas for Is Artin Cond, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/DepthZeroCuspidal/IsArtinCond.lean

import Mathlib
import Definitions.hex_1c.hex_6c.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_DepthZeroCuspidal_IsLevelOne
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_7a.hex_7e.Thm_GlobalTheory_StepData_IntM_add
import Theorems.hex_a2.hex_e0.Thm_GlobalTheory_StepData_MaxM_add
import Theorems.hex_d1.hex_4e.Thm_GlobalTheory_WeilDeligne_WD_ind

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain ValuativeRel Matrix Polynomial
open Formalism.ConjugateSelfDual ReciprocityTheory.Gal
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.Whittaker
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.G2
variable {Ω : Type} [Field Ω]
variable (A : ValuationSubring Ω) in

abbrev CondFamily : Type 1 :=
  ∀ (L : Type) [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] (v : HeightOneSpectrum (𝓞 L))
    (h : IsPlaceOver A v), WD h → ℤ
variable {A : ValuationSubring Ω}
structure IsArtinCond (c : CondFamily A) : Prop where
  add : ∀ (L : Type) [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] (v : HeightOneSpectrum (𝓞 L))
    (h : IsPlaceOver A v) (x y : WD h), c L v h (x.lpSum y) = c L v h x + c L v h y
  charPol : ∀ (L : Type) [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] (v : HeightOneSpectrum (𝓞 L))
    (h : IsPlaceOver A v) (x y : WD h), (∀ σ, x.charPol σ = y.charPol σ) → c L v h x = c L v h y
  char : ∀ (L : Type) [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] (v : HeightOneSpectrum (𝓞 L))
    (h : IsPlaceOver A v) (a : Weil h →* (v.adicCompletion L)ˣ) (ha : IsLocalArtin h a)
    (χ : (v.adicCompletion L)ˣ →* ℂˣ) (hχ : IsSmoothChar χ) (m : ℕ), HasExponent χ m →
    c L v h (WD.lpOfChar h (χ.comp a) (ha.smooth hχ)) = m
  ind : ∀ (K L : Type) [Field K] [NumberField K] [Algebra K Ω] [IsAlgClosure K Ω]
    [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω]
    (v : HeightOneSpectrum (𝓞 K)) (v' : HeightOneSpectrum (𝓞 L)) (h : IsPlaceOver A v) (h' : IsPlaceOver A v'),
    IsLocalExt L h → ∀ f : ℕ, normV v' = normV v ^ f →
      ∀ (x₁ x₂ : WD h') (y₁ y₂ : WD h), Induces x₁ y₁ → Induces x₂ y₂ → x₁.lpDim = 1 → x₂.lpDim = 1 →
        c K v h y₁ - c K v h y₂ = f * (c L v' h' x₁ - c L v' h' x₂)
  tame : ∀ (L : Type) [Field L] [NumberField L] [Algebra L Ω] [IsAlgClosure L Ω] (v : HeightOneSpectrum (𝓞 L))
    (h : IsPlaceOver A v) (y : WD h), IsIrrWD y → 2 ≤ y.lpDim → c L v h y ≤ y.lpDim → IsTameWD y
end PositivityTheory.LocalParametersCuspidal.DepthZeroGlueing.G2
end


