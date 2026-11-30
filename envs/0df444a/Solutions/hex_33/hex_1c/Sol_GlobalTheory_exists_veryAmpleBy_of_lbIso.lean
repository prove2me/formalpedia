-- Prove2me | solution 1 for GlobalTheory.exists_veryAmpleBy_of_lbIso
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:13:31.925876+00:00
-- url     : https://prove2.me/submissions/476cba79-f111-4553-9708-b4d40b05f6aa

import Mathlib
import Definitions.hex_d2.hex_db.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_IsAmpleLBOfRelAmpleOfIsAffine
import Definitions.hex_e8.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverMorphismRestrictOfRelAmple
import Definitions.hex_91.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_RelAmpleExternalTensorPowerGroupPower
import Definitions.hex_71.hex_4d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AbProj
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_ef.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_CovolumeBounds_IsProjOverIffIsProperAndExistsIsAmpleLB
import Theorems.hex_d1.hex_ad.Thm_GlobalTheory_exists_secMaps
import Theorems.hex_84.hex_eb.Thm_GlobalTheory_ProjSpace_iSup_nonzeroLocus_of_secMaps
import Theorems.hex_e7.hex_c4.Thm_GlobalTheory_ProjSpace_toProj_eq_of_secMaps


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.QCoh.Qcqs GlobalTheory.Cartier GlobalTheory.AbLaw GlobalTheory.ProjSpace GlobalTheory.LBGerm
variable {X Y Z S : Scheme.{0}}
variable {R : Type} [CommRing R] {L : LB X}
namespace GlobalTheory
theorem _root_.solution {f : X ⟶ Sp R} {B : LB X} (hL : L.IsLB) (hB : B.IsLB) (H : LBIso L B) {M : ℕ}
    {s : Fin (M + 1) → L.Sec} (h : VeryAmpleBy f L s) : ∃ t : Fin (M + 1) → B.Sec, VeryAmpleBy f B t := by
  obtain ⟨w, hw⟩ := H
  obtain ⟨hs, hc⟩ := (veryAmpleBy_iff f s).1 h
  choose t ht using fun i => exists_secMaps hL hB w hw (s i)
  refine ⟨t, (veryAmpleBy_iff f t).2 ⟨iSup_nonzeroLocus_of_secMaps hs hL hB ht, ?_⟩⟩
  rwa [toProj_eq_of_secMaps hs _ ht]
end GlobalTheory
