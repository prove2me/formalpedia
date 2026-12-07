-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.EulerThree.HalfWt.norm_parC
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T08:06:39.182776+00:00
-- url     : https://prove2.me/submissions/4fb6f470-886f-427a-8d78-8a871e22cd1c

import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_1e.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DifferentiableOnTprodCubicFactor
import Definitions.hex_97.hex_ff.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LocalLFactorRankThreeUnramified
import Theorems.hex_2d.hex_31.Thm_GlobalTheory_CompanionTheory_EulerThree_HalfWt_norm_localChar
import Theorems.hex_cd.hex_ed.Thm_GroundTheory_Automorphic_HeckeAlgebra_mul_apply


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
theorem _root_.solution (D : Dat) (c : HeckeCharacter ℚ) (v : Pl) : ‖parC D c v‖ = 1 := by
  rw [parC, MonoidHom.mul_apply, Units.val_mul, norm_mul, MonoidHom.inv_apply,
    Units.val_inv_eq_inv_val, norm_inv, (D.unit v).2, inv_one, norm_localChar, one_mul]
end GlobalTheory.CompanionTheory.EulerThree.HalfWt
