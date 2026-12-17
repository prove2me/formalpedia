-- Prove2me | solution 1 for GlobalTheory.LieHt.CoverGlue.dualMap_algebraMap
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-17T12:14:33.67472+00:00
-- url     : https://prove2.me/submissions/a801e34a-e56e-467e-b0e9-1e59f17a8694

import Mathlib
import Definitions.hex_75.hex_13.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_LieLatticeLocalBasisDescription
import Definitions.hex_36.hex_da.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LnStepFalse
import Definitions.hex_da.hex_03.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntegralPointOfLocalCover
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c0.hex_fe.Thm_GlobalTheory_CM_LieGlue_isPullback_dualMap


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain
open Formalism.BasicNotions Formalism.MainNotions ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.PullbackSections ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.Pj
open GlobalTheory.TrueGeo GlobalTheory.ProjVar GlobalTheory.CxPts GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.Mean4 GlobalTheory.Mean4O GlobalTheory.Toroidal GlobalTheory.LocM.Frm GlobalTheory.HeightParts
open GlobalTheory.GradedNorm GlobalTheory.LieHt
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory.LieSmooth
open MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LieHt GlobalTheory.LieHt.CoverGlue
namespace GlobalTheory.LieHt.CoverGlue
theorem _root_.solution {R F : Type} [CommRing R] [CommRing F] (f : R →+* F) :
    spMap (dualMap f) ≫ spMap (algebraMap R (DualNumber R)) = spMap (algebraMap F (DualNumber F)) ≫ spMap f :=
  (GlobalTheory.CM.LieGlue.isPullback_dualMap f).w
end GlobalTheory.LieHt.CoverGlue
