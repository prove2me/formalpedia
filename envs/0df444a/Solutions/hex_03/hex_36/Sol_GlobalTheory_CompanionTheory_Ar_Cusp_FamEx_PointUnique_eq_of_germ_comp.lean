-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.PointUnique.eq_of_germ_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T14:03:09.314299+00:00
-- url     : https://prove2.me/submissions/bc8824cf-284d-4f7b-94e5-1acde81d3ba7

import Mathlib
import Definitions.hex_17.hex_bd.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ExistsUniqueLeftBasisCoordsAdicCompletion
import Definitions.hex_e0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_IsHolPeriods
import Definitions.hex_96.hex_0d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsOver
import Definitions.hex_66.hex_3a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CoordsAtSmul
import Definitions.hex_f8.hex_ef.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_GenMapGermEqGenMapGerm
import Definitions.hex_7c.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_NormalSchemeCoordsInjective
import Theorems.hex_de.hex_c4.Thm_GlobalTheory_CompanionTheory_Ar_PB_VertClose_symm
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
open GroundTheory.Heights₂.Heights.LowerBoundFree GroundTheory.Heights₂.Heights.NineStatements GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cusp GlobalTheory.CompanionTheory.Ar.Cusp.FamEx GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.PointUnique
variable {X : Scheme.{0}} {Ω : Type} [Field Ω] {ξ : Spec (CommRingCat.of Ω) ⟶ X}
namespace GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.PointUnique
theorem _root_.solution {R : Type} [CommRing R] [IsLocalRing R] {z z' : Spec (CommRingCat.of R) ⟶ X}
    {U : X.Opens} (hU : IsAffineOpen U) (h : z (IsLocalRing.closedPoint R) ∈ U)
    (h' : z' (IsLocalRing.closedPoint R) ∈ U)
    (e : X.presheaf.germ U _ h ≫ Scheme.stalkClosedPointTo z =
      X.presheaf.germ U _ h' ≫ Scheme.stalkClosedPointTo z') : z = z' := by
  have key : ∀ (t : Spec (CommRingCat.of R) ⟶ X) (ht : t (IsLocalRing.closedPoint R) ∈ U),
      t = Spec.map (X.presheaf.germ U _ ht ≫ Scheme.stalkClosedPointTo t) ≫ hU.fromSpec := by
    intro t ht
    rw [Spec.map_comp, Category.assoc, ← IsAffineOpen.fromSpecStalk, hU.fromSpecStalk_eq_fromSpecStalk ht]
    exact (Scheme.Spec_stalkClosedPointTo_fromSpecStalk t).symm
  rw [key z h, key z' h', e]
end GlobalTheory.CompanionTheory.Ar.Cusp.FamEx.PointUnique
