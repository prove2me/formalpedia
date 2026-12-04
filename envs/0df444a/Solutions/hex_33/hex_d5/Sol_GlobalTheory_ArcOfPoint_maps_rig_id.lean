-- Prove2me | solution 1 for GlobalTheory.ArcOfPoint.maps_rig_id
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:15:19.274177+00:00
-- url     : https://prove2.me/submissions/5f189b06-2eed-47b6-a124-180a38abe944

import Mathlib
import Definitions.hex_ef.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsRationalPair
import Definitions.hex_56.hex_bb.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_LinearUniformisationTorsionIsomorphism
import Definitions.hex_1e.hex_77.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QValPullbackMulRamificationCompleteDvrStatement
import Definitions.hex_f3.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsCdvrExtensionQkPointsRationalStatement
import Definitions.hex_56.hex_75.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_GenericLieMultiplicitiesUniformisedGroupStatement
import Definitions.hex_54.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsGrpPullbackGenericFibre
import Definitions.hex_8b.hex_56.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_PsiUnitOnRescaleUniformizerOfQValStatement
import Definitions.hex_92.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NontrivialOfNotRangeSubsetAbLocusStatement
import Definitions.hex_08.hex_21.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsArcDataOfBadReductionFiniteExtension
import Theorems.hex_5b.hex_cf.Thm_GlobalTheory_IsGradedMap_id
import Theorems.hex_54.hex_bb.Thm_GlobalTheory_NoTorus_pmaps_id
import Theorems.hex_0b.hex_a9.Thm_GlobalTheory_Serre_IsLinearPullback_id
import Theorems.hex_4f.hex_2a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_maps_iff
import Theorems.hex_7c.hex_95.Thm_Reformulated_AutPerF_Bst_map_id
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Reformulated.AutPerF.Bst.map_id



set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ArcOfPoint
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open ReciprocityTheory.ChartRestriction.G.DVR.QForm (QVal IsQ bOf)
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.TauTwist Formalism.L2.Pj
namespace GlobalTheory.ArcOfPoint
theorem _root_.solution {R : Type} [CommRing R] [IsDomain R] (D : DegPre R)
    (he : eSec D.P.A ≫ 𝟙 _ = spMap (RingHom.id R) ≫ eSec D.P.A) :
    LB.Gen.Maps (LB.linCombIso (idW D.P.L) (K := PUnit) (fun _ => eSec D.P.A) (fun _ => 1)) D.rig
      (rigPullOf (G := D.P.A) (G' := D.P.A) (𝟙 _) (spMap (RingHom.id R)) he D.P.L D.rig) := by
  have hid : spMap (RingHom.id R) = 𝟙 _ := Spec.map_id _
  refine (maps_iff (idW _) _ (fun _ => eSec D.P.A) _ D.rig D.rig (spMap (RingHom.id R)) _
    (rigPull_le (G := D.P.A) (G' := D.P.A) (𝟙 _) (spMap (RingHom.id R)) he D.P.L) (fun _ => rfl)).2 ?_
  rw [hid]
  exact NoTorus.pmaps_id rfl (K := PUnit) (fun _ => eSec D.P.A) (fun _ => 1) D.rig_gen
end GlobalTheory.ArcOfPoint
