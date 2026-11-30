-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal.val_inv
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T12:13:27.282471+00:00
-- url     : https://prove2.me/submissions/bd70bbea-b91b-4ac8-80dc-c1a445efa2c3

import Mathlib
import Definitions.hex_f4.hex_39.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LocRatio
import Definitions.hex_78.hex_44.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GrGenOfIsFlagVBOn
import Definitions.hex_60.hex_29.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsExcisionNbhdAway
import Definitions.hex_78.hex_98.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GradedSandwichDegreeBoundStatement
import Definitions.hex_8f.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_RegularFunctionalSpecializesStatement
import Definitions.hex_75.hex_da.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LieModelLocalizationAtPrimeStatement
import Definitions.hex_2c.hex_59.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordValuationBoundLocalStatement
import Definitions.hex_5d.hex_77.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordDegreeBoundCharZero
import Theorems.hex_a3.hex_52.Thm_GlobalTheory_CompanionTheory_Ar_RootHt_FinLocal_unit_aux
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField TensorProduct Filter Topology Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open GlobalTheory.CompanionTheory.Ar.RootHt GroundTheory.Heights₂.Heights
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.RootHt GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Sp Ω ⟶ X} {R : Type} [CommRing R] [IsLocalRing R] {z : Sp R ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
theorem _root_.solution {a : Ω} {r : R} (hs : ValAt ξ z a r) (hu : IsUnit r) : ∃ r', r * r' = 1 ∧ ValAt ξ z a⁻¹ r' := by
  obtain ⟨h, s, rfl, rfl⟩ := hs
  obtain ⟨s', h1, h2⟩ := unit_aux (genMap ξ ⟨centre z, h⟩) (Scheme.stalkClosedPointTo z).hom
    (Scheme.isLocalHom_stalkClosedPointTo' z) s hu
  exact ⟨_, h1, h, s', h2, rfl⟩
end GlobalTheory.CompanionTheory.Ar.RootHt.FinLocal
