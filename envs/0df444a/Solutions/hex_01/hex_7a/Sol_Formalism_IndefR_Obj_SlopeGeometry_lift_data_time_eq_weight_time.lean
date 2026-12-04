-- Prove2me | solution 1 for Formalism.IndefR.Obj.SlopeGeometry.lift_data_time_eq_weight_time
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-04T06:17:34.043482+00:00
-- url     : https://prove2.me/submissions/0de4927d-e97a-4325-9d5e-6a0d51b34a45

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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Indef Formalism.L2.Indef.Tree Formalism.IndefR.Links Formalism.L2.Pj IxMeans IxMeans.MeansTie IxMeans.MeansTie2
variable {D : D7} {G : Type} [Group G] [Fintype G] {Pl0 I0 T : Type} {A3 : FamIn3 D.what₂.LL G Pl0 I0 (List ℕ) T D.R.m}
  {Ks : Type} [Field Ks] [NumberField Ks] [Algebra Ks D.what₂.LL]
variable (R : RealDat3 D A3 Ks) (F : Face3 D A3) (I : OnIn R.toRealDat) (J : SlopeArithmeticParameters R.toRealDat) (hd : NeZero D.host.d)
  {Q : Par D} (Γ : GeoIn Q (faceLiftPage R F I J hd)) (r4 : ℝ)
variable (i : Fin D.R.m)
namespace Formalism.IndefR.Obj.SlopeGeometry
theorem _root_.solution (hD : J.DY i = (Dn D : ℝ)) :
    (faceLiftFactor R F I (geoJ R F I J hd Γ r4) hd i).T = (Tn D (faceLiftPage R F I J hd) : ℝ) := by
  show ((⌈(faceLiftPage R F I J hd).PPT ^ 2 * J.DY i ^ 2 * (D.R.k : ℝ) / (D.R.m : ℝ)⌉ : ℤ) : ℝ) =
    ((⌈(faceLiftPage R F I J hd).PPT ^ 2 * (Dn D : ℝ) ^ 2 * (D.R.k : ℝ) / (D.R.m : ℝ)⌉₊ : ℕ) : ℝ)
  rw [hD, ← Int.natCast_ceil_eq_ceil (by positivity), Int.cast_natCast]
end Formalism.IndefR.Obj.SlopeGeometry
