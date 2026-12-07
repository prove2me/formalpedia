-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.HalfWt.multipliable_sub
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:10:23.191394+00:00
-- url     : https://prove2.me/submissions/98484d04-0bcf-4db0-ab0a-69480906626b

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
import Theorems.hex_d0.hex_a3.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_norm_parA
import Theorems.hex_af.hex_6a.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_norm_parB
import Theorems.hex_37.hex_b2.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_norm_parC
import Theorems.hex_f0.hex_59.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_two_le_pOf
import Theorems.hex_66.hex_14.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_pOf_injective
import Theorems.hex_b3.hex_44.Thm_GlobalTheory_CompanionTheory_EulerThree_multipliable_cubicFactor
import Theorems.hex_ca.hex_97.Thm_GroundTheory_LocalField_FormalGroup_IdealPoint_val_injective
import Theorems.hex_d5.hex_14.Thm_GroundTheory_LocalField_NormalLatticeData_val_injective


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Ad3 Ad3.S
noncomputable section
open NumberField IsDedekindDomain GroundTheory.Global GroundTheory.LocalField GroundTheory.Automorphic
open GroundTheory.Automorphic.GodementSection (localChar)
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.EulerThree GlobalTheory.CompanionTheory.EulerThree.HalfWt
open GlobalTheory.CompanionTheory.EulerThree
namespace GlobalTheory.CompanionTheory.EulerThree.HalfWt
theorem _root_.solution (hE : faceMap_comp_succAbove_castSucc) (D : Dat) (c : HeckeCharacter ℚ) (A : Set Pl) {s : ℂ}
    (hs : 1 < s.re) :
    Multipliable fun v : A => cubicFactor (pOf v) (parA D c v) (parB c v) (parC D c v) s :=
  multipliable_cubicFactor (p := fun v : A => pOf v) (a := fun v : A => parA D c v)
    (b := fun v : A => parB c v) (c := fun v : A => parC D c v)
    ((pOf_injective hE).comp Subtype.val_injective) (fun v => two_le_pOf hE v)
    (fun v => norm_parA D c v) (fun v => norm_parB c v) (fun v => norm_parC D c v) hs
end GlobalTheory.CompanionTheory.EulerThree.HalfWt
