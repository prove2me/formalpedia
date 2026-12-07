-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.HalfWt.local_l_factor_rank_three_unramified
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:06:41.768498+00:00
-- url     : https://prove2.me/submissions/85f5b499-b2f8-40b9-9bbf-6ce4e16b1487

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
import Theorems.hex_6e.hex_25.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_unr_mul
import Theorems.hex_14.hex_36.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_unr_inv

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
theorem _root_.solution (hE : faceMap_comp_succAbove_castSucc) {D : Dat} {c : HeckeCharacter ℚ} {δ : Bool} {S : Finset Pl}
    (hA : admitted D c δ S) {v : Pl} (hv : v ∉ S) (s : ℂ) :
    lf3 (D.ν v) (localChar c v) s = cubicFactor (pOf v) (parA D c v) (parB c v) (parC D c v) s := by
  have hν : IsUnramifiedChar (D.ν v) := D.unr v (fun h => hv (hA.bad h))
  have hc : IsUnramifiedChar (localChar c v) := hA.unr v hv
  rw [lf3, cubicFactor, hE.2 v _ (unr_mul hν hc), hE.2 v _ hc, hE.2 v _ (unr_mul (unr_inv hν) hc)]
  rfl
end GlobalTheory.CompanionTheory.EulerThree.HalfWt
