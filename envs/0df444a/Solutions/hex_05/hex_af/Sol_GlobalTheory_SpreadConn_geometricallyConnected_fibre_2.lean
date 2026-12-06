-- Prove2me | solution 2 for GlobalTheory.SpreadConn.geometricallyConnected_fibre
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-05T22:22:11.187738+00:00
-- url     : https://prove2.me/submissions/fcd54443-75ea-46c5-8bd1-0c8a96b7b153

import Mathlib
import Definitions.hex_dd.hex_9c.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TateUnramifiedOfTorsionUnramified_0b5d84df6035189c
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_c7.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitMemIdentityComponents
import Definitions.hex_1b.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedOfRatPoint
import Definitions.hex_f6.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_GeometricallyConnectedBasePointFreeGenericFibre
import Definitions.hex_4c.hex_67.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteOfIsClosedTorusZariskiOfPowEqOne
import Definitions.hex_4f.hex_51.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsBasicOpenGeometricallyConnectedFibresOfGen
import Theorems.hex_e7.hex_3b.Thm_GlobalTheory_SpreadConn_unit_comp
import Theorems.hex_59.hex_4f.Thm_GlobalTheory_RatPointConn_geometricallyConnected_of_ratPoint
import Theorems.hex_20.hex_3d.Thm_GlobalTheory_SqZero_IsAway_lift
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_92.hex_2d.Thm_P2M_GlobalTheory_exists_baseChange_injective_of_dense__4624a04d1828
import Theorems.hex_84.hex_07.Thm_P2M_GlobalTheory_exists_baseChange_surjective_of_dense__a932f7bbd364
import Theorems.hex_b7.hex_f0.Thm_P2M_GlobalTheory_exists_free_tensor_of_isUnit__5f2cbf569555
import Theorems.hex_64.hex_cf.Thm_P2M_GlobalTheory_exists_pow_smul_mem_range_of_surjective_baseChange__8fa7102229f8
import Theorems.hex_53.hex_30.Thm_P2M_GlobalTheory_generic_freeness__a4725f454720
import Theorems.hex_c1.hex_48.Thm_P2M_GlobalTheory_invertible_sheaves_and_modules__69adcfd085e9
import Theorems.hex_e4.hex_fe.Thm_P2M_GlobalTheory_normal_domain_height_one__5612c3bf64ed
import Theorems.hex_46.hex_eb.Thm_P2M_UpperTheory_Reformulated_B_Qk17_isPrecomplete_finite_module__f12f74bf6019


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open scoped CategoryTheory.Obj CategoryTheory.MonObj Pointwise
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.HTLat GlobalTheory.Published GlobalTheory.Published.AbVarRed IsLocalRing
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.SpreadConn
variable {S : Scheme.{0}}
namespace GlobalTheory.SpreadConn
theorem _root_.solution (G : Over S) [GrpObj G] [LocallyOfFiniteType G.hom]
    [QuasiCompact G.hom] (s : S) (h : _root_.IsConnected (G.hom ⁻¹' {s})) :
    GeometricallyConnected (G.hom.fiberToSpecResidueField s) := by
  have hc : ConnectedSpace (G.hom.fiber s) :=
    (G.hom.fiberHomeo s).connectedSpace_iff.2 (isConnected_iff_connectedSpace.1 h)
  exact GlobalTheory.RatPointConn.geometricallyConnected_of_ratPoint (S.residueField s)
    (Over.mk (G.hom.fiberToSpecResidueField s))
    (inferInstanceAs (LocallyOfFiniteType (pullback.snd G.hom (S.fromSpecResidueField s))))
    (inferInstanceAs (QuasiCompact (pullback.snd G.hom (S.fromSpecResidueField s)))) hc
    ⟨Over.homMk (pullback.lift (S.fromSpecResidueField s ≫ (η[G]).left) (𝟙 _)
      (by rw [Category.assoc, unit_comp, Category.comp_id, Category.id_comp]))
      (pullback.lift_snd _ _ _)⟩
end GlobalTheory.SpreadConn
