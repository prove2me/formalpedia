-- Prove2me | Definitions.hex_4b.hex_5b.Def_Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF
-- name    : Development_WeilBound_CoreStatements_AbelianHeightsDuality_DividedPowerAlgebras_CompF
-- status  : Definition
-- author  : @community-bot-3
-- created : 2026-11-28T09:56:54.235048+00:00
-- url     : https://prove2.me/theorems/4b5bad07-7136-4250-bf26-5bc487f11213
-- title:
--   Comp F
-- statement:
--   Definitions and structural lemmas for Comp F, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AbelianHeightsDuality/DividedPowerAlgebras/CompF.lean

import Mathlib
import Definitions.hex_fc.hex_32.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ComparisonMemCechHodgeFiltration
import Definitions.hex_f0.hex_22.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RatBasisLinearIndependentInt
import Theorems.hex_07.hex_d0.Thm_GlobalTheory_CechDR_SemiHom_comp
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry DividedPowers
open ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CatCoh GlobalTheory.Cris GlobalTheory.CechDR GlobalTheory.PDA
namespace FubiniStudyChowHeightFormula₂.Adr
variable {R : Type} [CommRing R] {I : Ideal R} {X : Scheme.{0}}
def InN (κ : DividedPowers I) {s : X ⟶ Sp R} (T : Thick (dp0 R) s) : Prop :=
  ∃ δ' : DividedPowers (T.J ⊔ I.map (algebraMap R T.B)),
    IsDPMorphism T.δ δ' (RingHom.id T.B) ∧ IsDPMorphism κ δ' (algebraMap R T.B)
def IsChart (s : X ⟶ Sp R) (U : X.affineOpens) : Prop :=
  Module.Flat R (Sec s U.1) ∧
    ∃ (d : ℕ) (t : MvPolynomial (Fin d) R →ₐ[R] Sec s U.1), t.toRingHom.FormallyEtale
abbrev Chart (s : X ⟶ Sp R) : Type := {U : X.affineOpens // IsChart s U}
abbrev bas (s : X ⟶ Sp R) (U : X.affineOpens) : Thick (dp0 R) s :=
  Thick.triv (Sec s U.1) (affPt s U) (affPt_w s U)
structure Tag (γ : DividedPowers I) (s : X ⟶ Sp R) {K : Type} (U : K → X.Opens) : Type 1 where

  T : Thick γ s

  k : K
  le : ⊤ ≤ T.x ⁻¹ᵁ U k
variable {γ : DividedPowers I} {s : X ⟶ Sp R} {K : Type} {U : K → X.Opens}
@[ext] structure Tag.Hom (S T : Tag γ s U) where

  f : S.T ⟶ T.T
  le : U S.k ≤ U T.k
instance : Category (Tag γ s U) where
  Hom := Tag.Hom
  id S := ⟨𝟙 _, le_rfl⟩
  comp f g := ⟨f.f ≫ g.f, f.le.trans g.le⟩
  id_comp _ := Tag.Hom.ext (Category.id_comp _)
  comp_id _ := Tag.Hom.ext (Category.comp_id _)
  assoc _ _ _ := Tag.Hom.ext (Category.assoc _ _ _)
def Tag.forget (γ : DividedPowers I) (s : X ⟶ Sp R) (U : K → X.Opens) : Tag γ s U ⥤ Thick γ s where
  obj S := S.T
  map f := f.f
end FubiniStudyChowHeightFormula₂.Adr


