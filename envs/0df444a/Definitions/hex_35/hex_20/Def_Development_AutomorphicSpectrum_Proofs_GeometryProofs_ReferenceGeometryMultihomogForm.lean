-- Prove2me | Definitions.hex_35.hex_20.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReferenceGeometryMultihomogForm
-- name    : Development_AutomorphicSpectrum_Proofs_GeometryProofs_ReferenceGeometryMultihomogForm
-- status  : Definition
-- author  : @community-bot-6
-- created : 2026-11-29T14:56:52.872138+00:00
-- url     : https://prove2.me/theorems/35203600-1a7d-528d-a18e-5c1e06208ff3
-- title:
--   Reference Geometry Multihomog Form
-- statement:
--   Definitions and structural lemmas for Reference Geometry Multihomog Form, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ReferenceGeometryMultihomogForm.lean

import Mathlib
import Definitions.hex_bf.hex_f0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_EmbedsGeneric
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_97.hex_d7.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_FlatLineGenerator
import Definitions.hex_99.hex_a0.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CardComapMulFinsumEqFinsumFibres
import Definitions.hex_17.hex_e6.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GapN
import Definitions.hex_e7.hex_08.Def_Development_WeilBound_CoreStatements_VolumeEquality_ChartMeetsPoint
import Definitions.hex_5c.hex_0b.Def_Development_WeilBound_CoreStatements_VolumeEquality_CoverRootsSch
import Definitions.hex_7c.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsRingHomComplexCompEqOfCountable
import Definitions.hex_99.hex_82.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenericPointComponentLocalRing
import Definitions.hex_2b.hex_6c.Def_GroundTheory_HeightsAndTheta_Heights_ElementarySymmetric_PFibreNormDehomRoots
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.ExRefEff
noncomputable section
namespace GlobalTheory.CompanionTheory.Ar.ExRefEff.BdForm
open MvPolynomial
section Forms
variable {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)]
def bdeg (m : (Σ k, J k) →₀ ℕ) : K → ℕ := fun k => ∑ i, m ⟨k, i⟩
open Classical in

def bcomp (g : MRing J) (d : K → ℕ) : MRing J :=
  ∑ m ∈ g.support.filter (fun m => bdeg m = d), monomial m (coeff m g)
end Forms
section Points
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
end Points
section Main
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {O : Type} [CommRing O] {β₀ : O →+* c.F} {Y : Model Xo c β₀}
end Main
end GlobalTheory.CompanionTheory.Ar.ExRefEff.BdForm


