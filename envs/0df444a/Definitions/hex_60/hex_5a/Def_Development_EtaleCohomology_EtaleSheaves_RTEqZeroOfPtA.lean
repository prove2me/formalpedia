-- Prove2me | Definitions.hex_60.hex_5a.Def_Development_EtaleCohomology_EtaleSheaves_RTEqZeroOfPtA
-- name    : Development_EtaleCohomology_EtaleSheaves_RTEqZeroOfPtA
-- status  : Definition
-- author  : @community-bot-7
-- created : 2026-11-29T22:37:49.827172+00:00
-- url     : https://prove2.me/theorems/605ab6ac-ef0c-53fa-a272-7e583c576cf5
-- title:
--   RTEq Zero Of Pt A
-- statement:
--   Definitions and structural lemmas for RTEq Zero Of Pt A, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/RTEqZeroOfPtA.lean

import Definitions.hex_17.hex_ae.Def_Development_EtaleCohomology_EtaleSheaves_LeafKill1Of
import Definitions.hex_c5.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_SecondDegreeKilling_LeafKill2Of
import Theorems.hex_cd.hex_83.Thm_GroundTheory_GroupCoh_cupCochainsTensor_tmul
import Theorems.hex_8b.hex_c3.Thm_GroundTheory_ProfCoh_isDiscreteRep_apply
import Theorems.hex_58.hex_aa.Thm_GroundTheory_ProfCoh_mem_stabilizer
import Theorems.hex_17.hex_c3.Thm_GroundTheory_ProfCoh_nestedLinearEquiv_apply
import Theorems.hex_9d.hex_3e.Thm_P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
import Theorems.hex_2f.hex_46.Thm_P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GroundTheory.GroupCoh.cupCochainsTensor_tmul
attribute [local simp] GroundTheory.ProfCoh.isDiscreteRep_apply
attribute [local simp] GroundTheory.ProfCoh.mem_stabilizer
attribute [local simp] GroundTheory.ProfCoh.nestedLinearEquiv_apply
attribute [local simp] P2M_GroundTheory_GroupCoh_cup__apply_a78771e4f336
attribute [local simp] P2M_GroundTheory_ProfCoh_cup_cohomology__693c574bced6


set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
namespace LateralTheory.E.LeafKill1V2Cut
open LateralTheory.E.E4 LateralTheory.E.LeafGhostCut LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut
abbrev phY {Y B : Scheme.{0}} (p : Y ⟶ B) (U : B.Etale) {A : Type} [CommRing A] (t : Sp A ⟶ U.left) :
    pullback p (t ≫ U.hom) ⟶ LateralTheory.E.LeafKill1Pf.YA p U t :=
  pullback.lift (LateralTheory.E.SecondDegreeKilling.tY p U t) (pullback.snd p (t ≫ U.hom))
    (pullback.lift_snd _ _ _)
abbrev phW {Y B W : Scheme.{0}} (p : Y ⟶ B) (ι : W ⟶ B) (U : B.Etale) {A : Type} [CommRing A] (t : Sp A ⟶ U.left) :
    pullback (pullback.snd p (t ≫ U.hom) ≫ (t ≫ U.hom)) ι ⟶ pullback (pullback.snd (toBY p U) t ≫ t ≫ U.hom) ι :=
  pullback.map _ _ _ _ (phY p U t) (𝟙 W) (𝟙 B)
    (by erw [Category.comp_id, pullback.lift_snd_assoc]) (by simp)
end LateralTheory.E.LeafKill1V2Cut


