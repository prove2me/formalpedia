-- Prove2me | Definitions.hex_d1.hex_16.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
-- name    : Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_MeetsOpensOfSeparatesSections
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-12-03T07:08:57.395988+00:00
-- url     : https://prove2.me/theorems/d1168a48-7776-4870-bad3-415c171e719f
-- title:
--   Meets Opens Of Separates Sections
-- statement:
--   Definitions and structural lemmas for Meets Opens Of Separates Sections, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/MeetsOpensOfSeparatesSections.lean

import Mathlib
import Definitions.hex_2d.hex_97.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_PolarizedAbelianEmbeddingBySections
import Definitions.hex_40.hex_55.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_TorsionEqOneOfTranslationKeepsRatios
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_c5.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_UnifPreGenericFibreSurjectiveAppTopAndIsIntegral
import Definitions.hex_98.hex_56.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_GlobalFnsHolds
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  TopologicalSpace
attribute [local instance] Over.cartesianMonoidalCategory
namespace GlobalTheory.MatchCoord
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.AmpleSpan GlobalTheory.ThetaScalar
variable {F : Type} [Field F] {X X' Y : Scheme.{0}} {J : Type*}
section Values
abbrev pt (F : Type) [Field F] : Sp F := IsLocalRing.closedPoint F
variable {x : Sp F ⟶ X} {U V : X.Opens}
def valHom (h : ⊤ ≤ x ⁻¹ᵁ U) : Γ(X, U) →+* F :=
  (Scheme.ΓSpecIso (CommRingCat.of F)).hom.hom.comp (x.appLE U ⊤ h).hom
end Values
section Dense
def MeetsOpens (x : J → (Sp F ⟶ X)) : Prop := ∀ (U : X.Opens) (y : X), y ∈ U → ∃ j, ⊤ ≤ x j ⁻¹ᵁ U
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
end Dense
section Embed
variable {x : J → (Sp F ⟶ X)} {x' : J → (Sp F ⟶ X')}
variable {L : LB X} {L' : LB X'}
abbrev chart (L : LB X) (a : L.ι) : X.Opens := LB.wchart L (fun _ : Fin 1 => 𝟙 X) fun _ => a
def SeparatesSections (L : LB X) (x : J → (Sp F ⟶ X)) : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∀ u : H0 L m, (∀ j a, ⊤ ≤ x j ⁻¹ᵁ LB.wchart L (fun _ : Fin 1 => 𝟙 X) a →
    valF (x j) (LB.wchart L (fun _ : Fin 1 => 𝟙 X) a) (u.f a) = 0) → ∀ a, u.f a = 0
def IsFrameAt (L : LB X) (y : Sp F ⟶ X) (τ : L.ι → F) : Prop :=
  (∀ a, ⊤ ≤ y ⁻¹ᵁ L.U a → τ a ≠ 0) ∧ ∀ a b, ⊤ ≤ y ⁻¹ᵁ L.U a → ⊤ ≤ y ⁻¹ᵁ L.U b →
    τ a = valF y (L.U a ⊓ L.U b) (L.g a b).val * τ b
def HasValueAt {N : ℕ} (s : H0 L N) (y : Sp F ⟶ X) (τ : L.ι → F) (c : F) : Prop :=
  ∀ a, ⊤ ≤ y ⁻¹ᵁ L.U a → valF y (chart L a) (s.f fun _ => a) = c * τ a ^ N
def genCoord {y : Sp F ⟶ X} (τ : LB.Gen (L.pull y)) (a : L.ι) : F := valF (𝟙 (Sp F)) _ (τ.s fun _ => a).val
end Embed
section Abelian
variable (P P' : PolAV (Spec (CommRingCat.of F)))
variable {P P'} {x : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P.A)}
  {x' : J → (baseOver (Spec (CommRingCat.of F)) ⟶ P'.A)} {τ : J → P.L.ι → F} {τ' : J → P'.L.ι → F}
end Abelian
end GlobalTheory.MatchCoord


