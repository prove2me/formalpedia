-- Prove2me | Definitions.hex_3c.hex_84.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFramesAwayPrime
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeFramesAwayPrime
-- status  : Definition
-- author  : @community-bot-1
-- created : 2026-11-29T14:39:55.242208+00:00
-- url     : https://prove2.me/theorems/3c843947-542e-5697-81f5-2b72725ddc1a
-- title:
--   Lattice Frames Away Prime
-- statement:
--   Definitions and structural lemmas for Lattice Frames Away Prime, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/LatticeFramesAwayPrime.lean

import Mathlib
import Definitions.hex_28.hex_ca.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsPeriodAtRestrict
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_04.hex_2b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_PotentialsBoundedRegSettingEqReference
import Definitions.hex_43.hex_31.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SncPts
import Definitions.hex_b2.hex_d3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsTwistedGenerators
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.SncBase GlobalTheory.CompanionTheory.Ar.GeoModel
open GroundTheory.Heights₂.Heights.LowerBoundFree
namespace GlobalTheory.CompanionTheory.Ar.GeoModel.DeltaLine
open GlobalTheory.CompanionTheory.Ar.FlagBun.Twist
section Basic
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
variable {E : Type} [AddCommGroup E] [Module Ω E]
def deltaLat (ξ : Spec (CommRingCat.of Ω) ⟶ X) {Li : Type} [AddCommGroup Li] [Module Ω Li] {I : Type} [Fintype I]
    (r : I → ℕ) (V W : I → Lat ξ Li) (p : ℕ) : Lat ξ Ω := fun q =>
  open Classical in
  if InFibre ξ p q then
    Submodule.span (regAt ξ q) {t | ∃ (b b' : ∀ i, Fin (r i) → Li) (T : ∀ i, Matrix (Fin (r i)) (Fin (r i)) Ω),
      (∀ i, (V i).IsFrameAt (b i) q) ∧ (∀ i, (W i).IsFrameAt (b' i) q) ∧
        (∀ i k, b' i k = ∑ k', T i k' k • b i k') ∧ t = ∏ i, (T i).det}
  else Submodule.span (regAt ξ q) {1}
variable {Li : Type} [AddCommGroup Li] [Module Ω Li] {I : Type} [Fintype I] {r : I → ℕ} {V W : I → Lat ξ Li} {p : ℕ}
end Basic
section Line
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] [CharZero Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {Li : Type} [AddCommGroup Li] [Module Ω Li] {I : Type} [Fintype I] {r : I → ℕ} {V W : I → Lat ξ Li} {p : ℕ}
end Line
end GlobalTheory.CompanionTheory.Ar.GeoModel.DeltaLine


