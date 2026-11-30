-- Prove2me | solution 1 for GlobalTheory.CubCompare.gs_comp
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T00:14:34.929743+00:00
-- url     : https://prove2.me/submissions/2ec1517c-3135-472e-a2dd-d35a36f4ad35

import Mathlib
import Definitions.hex_4f.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_PointEqOfSubsingleton
import Definitions.hex_ee.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_CMModuli_CubicalSymmetricTriv
import Definitions.hex_d1.hex_14.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsAffineWeightUnits
import Definitions.hex_18.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsUniqueRigMulRight
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.UU GlobalTheory.IndefiniteRowSideFullHecke.CubicalSymmetricTriv
attribute [local instance] Over.cartesianMonoidalCategory
noncomputable section
open GlobalTheory GlobalTheory.CubCompare
variable {S S' : Scheme.{0}}
variable {X : Type} [AddCommGroup X] {G : Over S} [GrpObj G]
namespace GlobalTheory.CubCompare
theorem _root_.solution {Y Z Z' : Scheme.{0}} (ρ : Z' ⟶ Z) (r : Z ⟶ Y) (V : Y.Opens) (z : Z') (h : r (ρ z) ∈ V) (u : Γ(Y, V)) :
    gs (ρ ≫ r) z V u = (ρ.stalkMap z).hom (gs r (ρ z) V u) := by
  rw [gs_eq (ρ ≫ r) z V h, gs_eq r _ V h]
  exact (Scheme.Hom.germ_stalkMap_apply ρ (r ⁻¹ᵁ V) z h _).symm
end GlobalTheory.CubCompare
