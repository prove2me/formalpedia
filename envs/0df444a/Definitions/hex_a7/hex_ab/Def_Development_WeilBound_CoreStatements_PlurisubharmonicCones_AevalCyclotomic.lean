-- Prove2me | Definitions.hex_a7.hex_ab.Def_Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalCyclotomic
-- name    : Development_WeilBound_CoreStatements_PlurisubharmonicCones_AevalCyclotomic
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T14:49:25.04339+00:00
-- url     : https://prove2.me/theorems/a7ab6e6f-14c5-5c01-8004-c245dcacb4ca
-- title:
--   Aeval Cyclotomic
-- statement:
--   Definitions and structural lemmas for Aeval Cyclotomic, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PlurisubharmonicCones/AevalCyclotomic.lean

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_3c.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_AbelianPartLatticeEigenCompat
import Definitions.hex_75.hex_5c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CuspCorrespondenceBound
import Definitions.hex_9e.hex_36.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeEvalFractionField
import Definitions.hex_cd.hex_8c.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieLatticeStableUnderAction
import Definitions.hex_62.hex_41.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LatticeEigenVectorBundleStatement
import Definitions.hex_d0.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LabelEmbeddingInjectiveStatement
import Definitions.hex_82.hex_4b.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieOmegaLatticeVectorBundleStatement
import Definitions.hex_a2.hex_87.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_SandwichPointOverFieldExtStatement
import Definitions.hex_27.hex_31.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelGeo
import Theorems.hex_46.hex_48.Thm_GlobalTheory_IsBicharacter_map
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
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Filter Topology
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
open GroundTheory.Heights₂.Heights.LowerBoundFree GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace LevelTowerAlt.LocalPrimeBound
section Lin
variable {F V O : Type} [Field F] [AddCommGroup V] [Module F V] [CommRing O]
end Lin
section Pt
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
  {R : Type} [CommRing R] [IsLocalRing R]
variable {G : Over X} [GrpObj G] {Li : Type} [AddCommGroup Li] [Module Ω Li] (M : LieModel G ξ Li)
  (z : Spec (CommRingCat.of R) ⟶ X) {C : Type} [Field C] [Algebra R C] {EC : Type} [AddCommGroup EC] [Module C EC]
  (MC : LieModel G (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ z) EC)
end Pt
section Model
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {D : Datum H} {l : Tor.Level H}
  {Xo : Moduli D l} {c : Coeff l} {Y : Model Xo c (algebraMap (𝓞 c.F) c.F)} {S : Finset ℕ}
  {Ω : Type} [Field Ω] {K : Type} [Fintype K] {J : K → Type} [∀ k, Fintype (J k)] {y : (Σ k, J k) → Ω}
  (𝔐 : HodgeCpt Y S y) {R : Type} [CommRing R] [IsLocalRing R] (z : Sp R ⟶ 𝔐.X)
variable {C : Type} [Field C] [CharZero C] [Algebra R C] {EC : Type} [AddCommGroup EC] [Module C EC] [Module R EC]
  [IsScalarTower R C EC] (MC : LieModel 𝔐.t.G (Spec.map (CommRingCat.ofHom (algebraMap R C)) ≫ z) EC)
  (ρC : 𝓞 E →+* Module.End C EC) (hact : MC.IsActOf 𝔐.t.act.act ρC)
end Model
end LevelTowerAlt.LocalPrimeBound


