-- Prove2me | solution 1 for Formalism.IndefR.Obj.SlopeGeometry.defTie
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-12-04T12:17:59.159067+00:00
-- url     : https://prove2.me/submissions/c0297f5a-ca95-4ddc-8ebe-2e8771698b87

import Definitions.hex_50.hex_e2.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_OnObjOf3XEq
import Definitions.hex_2f.hex_fe.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsGenFrGenFr
import Definitions.hex_ae.hex_ef.Def_Formalism_LocalToGlobal_ProjectiveLattices_FamilyUniformisationBasePointOrthogonalBis
import Definitions.hex_e6.hex_54.Def_Formalism_LocalToGlobal_IndefiniteForms_IndefiniteTree_RealCubicMeans_LeafBounds_LeafMeans_LeastMultipleEightGeBound
import Definitions.hex_93.hex_74.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_TheoremA
import Definitions.hex_f7.hex_2d.Def_Development_WeilBound_SupplementaryPages_FaceFrameMatrix
import Definitions.hex_23.hex_51.Def_Formalism_LocalToGlobal_IndefiniteReal_LeafObjects_LiftDataTimeEqWeightTime

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Filter Topology
open scoped ComplexConjugate
open Formalism Formalism.IndefR Formalism.IndefR.Obj Formalism.IndefR.Obj.SlopeGeometry
open Formalism.L2.Pj ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.L2.Indef.Tree IxMeans IxMeans.MeansTie
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable {Q : Par D} (P : SlopeBoundParameters) (S : SharpGeo Q (Msh D P)) (i : Fin D.R.m)
variable (El : ELocIn P S i)
variable (B : MbarIn P S i) (r4 lmu : ℝ)
namespace Formalism.IndefR.Obj.SlopeGeometry
theorem _root_.solution (hrd : P.rd = (dE D : ℝ) ^ ((1 : ℝ) / (2 * (D.R.f : ℝ)))) :
    DefTie (packGeo P S i El B r4 lmu) (lvOf D P i lmu (elocOf P S i El)) :=
  ⟨fun _ => rfl, fun _ => rfl, hrd, fun _ => rfl, fun _ => rfl, rfl, rfl, rfl, rfl, fun _ => rfl⟩
end Formalism.IndefR.Obj.SlopeGeometry
