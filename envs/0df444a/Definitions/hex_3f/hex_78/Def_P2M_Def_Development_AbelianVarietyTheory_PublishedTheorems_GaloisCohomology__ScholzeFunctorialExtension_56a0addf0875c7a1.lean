-- Prove2me | Definitions.hex_3f.hex_78.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ScholzeFunctorialExtension_56a0addf0875c7a1
-- name    : P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ScholzeFunctorialExtension_56a0addf0875c7a1
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:50:50.617152+00:00
-- url     : https://prove2.me/theorems/3f78271f-039e-5a4f-b76a-d6449fcaf751
-- title:
--   Scholze Functorial Extension
-- statement:
--   Definitions and structural lemmas for Scholze Functorial Extension, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/PublishedTheorems/GaloisCohomology₂/ScholzeFunctorialExtension.lean

import Mathlib
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_Langlands
import Definitions.hex_06.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsLevelProjLevelProj
import Definitions.hex_50.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_TwistedInnerProducts_IsSubquotientDetRepParInd
import Theorems.hex_a0.hex_26.Thm_Formalism_BasicNotions_DGamDef_one
import Theorems.hex_da.hex_3f.Thm_Formalism_FrobeniusOrbits_Group_ind
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_ef.hex_5e.Thm_Formalism_GradedWeylDivisibility_CoeffHom_one
import Theorems.hex_b6.hex_5b.Thm_Formalism_HN_twist
import Theorems.hex_13.hex_26.Thm_GlobalTheory_LocLanglands_PlaceIso_refl
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp
import Theorems.hex_51.hex_79.Thm_GlobalTheory_SmGL_IsSubquotient_refl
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
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.WeilDeligne
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
namespace GlobalTheory.LocLanglands
variable {E Ω : Type} [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω]
  {A : ValuationSubring Ω} {w : HeightOneSpectrum (𝓞 E)} {h : IsPlaceOver A w}
structure FunctorialLaws (σ : IrrGL (w.adicCompletion E) → WD h) : Prop where

  dim : ∀ x, (σ x).lpDim = x.1

  mono0 : ∀ x, (σ x).mono0

  one : ∀ (a : Weil h →* (w.adicCompletion E)ˣ) (ha : IsLocalArtin h a) (χ : (w.adicCompletion E)ˣ →* ℂˣ)
    (hχ : IsSmoothChar χ), σ (.ofChar χ hχ) = WD.lpOfChar h (χ.comp a) (ha.smooth hχ)

  ind : ∀ (x : IrrGL (w.adicCompletion E)) (t : ℕ) (y : Fin t → IrrGL (w.adicCompletion E))
    (hd : ∑ i, (y i).1 = x.1), (∀ i, 0 < (y i).1) → IsSubquotient x.rep (prodIrr y hd) → σ x = sumList (List.ofFn fun i => σ (y i))

  twist : ∀ x χ hχ, σ (x.tw χ hχ) = (σ x).lpChar (σ (.ofChar χ hχ))

  iwahoriFixed : ∀ x : IrrGL (w.adicCompletion E), (σ x).unr → fixed x.rep (iwahori (w.adicCompletion E) (Fin x.1)) ≠ ⊥
end GlobalTheory.LocLanglands
namespace GlobalTheory.Published
open GlobalTheory.LocLanglands
def ScholzeFunctorialExtension : Prop :=
  ∃ σ : ∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
      (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w), IrrGL (w.adicCompletion E) → WD h,
    (∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
      (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w), FunctorialLaws (σ E Ω A w h)) ∧
    (∀ (E Ω : Type) [Field E] [NumberField E] [Field Ω] [Algebra E Ω] [IsAlgClosure E Ω] (A : ValuationSubring Ω)
      (w : HeightOneSpectrum (𝓞 E)) (h : IsPlaceOver A w)
      (E' Ω' : Type) [Field E'] [NumberField E'] [Field Ω'] [Algebra E' Ω'] [IsAlgClosure E' Ω'] (A' : ValuationSubring Ω')
      (w' : HeightOneSpectrum (𝓞 E')) (h' : IsPlaceOver A' w'), FieldCompatible (σ E Ω A w h) (σ E' Ω' A' w' h')) ∧
    ∀ (K L Ω : Type) [Field K] [NumberField K] [Field L] [NumberField L] [Field Ω] [Algebra K Ω] [IsAlgClosure K Ω]
      [Algebra L Ω] [IsAlgClosure L Ω] [Algebra K L] [IsScalarTower K L Ω] (A : ValuationSubring Ω)
      (v : HeightOneSpectrum (𝓞 K)) (v' : HeightOneSpectrum (𝓞 L)) (h : IsPlaceOver A v) (h' : IsPlaceOver A v')
      (f : v.adicCompletion K →+* v'.adicCompletion L), Continuous f →
      (∀ z : K, f (algebraMap K _ z) = algebraMap L _ (algebraMap K L z)) →
      letI : Algebra (v.adicCompletion K) (v'.adicCompletion L) := f.toAlgebra
      (Module.finrank (v.adicCompletion K) (v'.adicCompletion L)).Prime →
      (∃ s : v'.adicCompletion L ≃ₐ[v.adicCompletion K] v'.adicCompletion L, s ≠ 1) →
      ∀ (x : IrrGL (v.adicCompletion K)) (y : IrrGL (v'.adicCompletion L)), x.IsCusp →
        (∀ s : v'.adicCompletion L ≃ₐ[v.adicCompletion K] v'.adicCompletion L, s ≠ 1 → LBC.IsLBCCl s x y) →
        WDRel (RingEquiv.refl Ω) (σ K Ω A v h x) (σ L Ω A v' h' y)
end GlobalTheory.Published
end


