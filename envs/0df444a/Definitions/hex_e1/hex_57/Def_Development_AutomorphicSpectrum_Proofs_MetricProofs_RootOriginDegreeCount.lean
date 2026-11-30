-- Prove2me | Definitions.hex_e1.hex_57.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCount
-- name    : Development_AutomorphicSpectrum_Proofs_MetricProofs_RootOriginDegreeCount
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:21:21.348679+00:00
-- url     : https://prove2.me/theorems/e15772a6-d25c-5bb5-a3eb-0e709b591c37
-- title:
--   Root Origin Degree Count
-- statement:
--   Definitions and structural lemmas for Root Origin Degree Count, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/MetricProofs/RootOriginDegreeCount.lean

import Mathlib
import Definitions.hex_cb.hex_cb.Def_Development_AutomorphicSpectrum_Definitions_MetricPeriods_VolumeInputs
import Definitions.hex_db.hex_23.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_TowerOrigin
import Definitions.hex_fa.hex_08.Def_Development_AutomorphicSpectrum_Proofs_MetricProofs_SumFundCoMulSumIic
import Definitions.hex_50.hex_bb.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ComplexPointsIffCentres
import Definitions.hex_9e.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegAtIffChartLocalizationStatement
import Definitions.hex_fe.hex_c9.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RootOriginCoordField
import Definitions.hex_16.hex_b3.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AlgebraicElementHomogRelation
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
open MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Top GlobalTheory.CompanionTheory.Ar.Small
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.Small.Fund
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.Small.RepAt
section Val
open AlgebraicGeometry CategoryTheory
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {z : Spec (CommRingCat.of ℂ) ⟶ X}
def evalHom (z : Spec (CommRingCat.of ℂ) ⟶ X) : X.presheaf.stalk (centre z) →+* ℂ :=
  (Scheme.stalkClosedPointTo z).hom
end Val
section Forms
open GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
def mono (c : ∀ k, J k) (e : K → ℕ) : MRing J := ∏ k, X ⟨k, c k⟩ ^ e k
end Forms
end GlobalTheory.CompanionTheory.Ar.Small.RepAt
namespace GlobalTheory.CompanionTheory.Ar.Small.RepAt
section Chart
open AlgebraicGeometry CategoryTheory GlobalTheory.CompanionTheory.Ar.AlgPoly
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {z : Spec (CommRingCat.of ℂ) ⟶ X} {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
  {y : (Σ k, J k) → Ω} {w : (Σ k, J k) → ℂ}
end Chart
section Ident
end Ident
end GlobalTheory.CompanionTheory.Ar.Small.RepAt
namespace GlobalTheory.CompanionTheory.Ar.Small
end GlobalTheory.CompanionTheory.Ar.Small


