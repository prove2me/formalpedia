-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.Rgads.e1b
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-06T08:07:36.869868+00:00
-- url     : https://prove2.me/submissions/8556f6a6-3293-49ab-8306-3cdc79795b41

import Mathlib
import Definitions.hex_b2.hex_af.Def_PositivityTheory_AutomorphicForms_PublishedInputs_CuspidalContinuity_ArchimedeanCuspidal_StripEstimates_FaceMapCompSuccAboveCastSucc
import Definitions.hex_4e.hex_d7.Def_GroundTheory_GlobalFields_TateThesis_RootNumberLocalPlace
import Definitions.hex_d3.hex_33.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AbsNormEqPrimesEquiv
import Theorems.hex_27.hex_2b.Thm_GlobalTheory_CompanionTheory_Rgads_absNorm_eq_primesEquiv
import Theorems.hex_30.hex_da.Thm_GroundTheory_Automorphic_UnitaryRep_IsEquivalent_symm
import Theorems.hex_dd.hex_eb.Thm_GroundTheory_Global_residueCard_adicCompletion
import Theorems.hex_74.hex_1f.Thm_GroundTheory_LocalField_localLFactor_of_isUnramified


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GroundTheory.LocalField GroundTheory.Global
open Ad3 Ad3.S
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Rgads
namespace GlobalTheory.CompanionTheory.Rgads
theorem _root_.solution : faceMap_comp_succAbove_castSucc := by
  refine ⟨⟨Rat.HeightOneSpectrum.primesEquiv, fun v => (absNorm_eq_primesEquiv v).symm⟩,
    fun v μ h s => ?_⟩
  rw [localLFactor_of_isUnramified h, residueCard_adicCompletion]
  rfl
end GlobalTheory.CompanionTheory.Rgads
