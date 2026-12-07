-- Prove2me | solution 1 for PositivityTheory.LocInh.reg_galB_eigen
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-06T23:11:05.486112+00:00
-- url     : https://prove2.me/submissions/fba83c06-0cf6-4332-bf4f-5ef49413921a

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_ed.hex_e4.Def_GroundTheory_PAdicHodge_BCrisRegularFinal
import Definitions.hex_bb.hex_4b.Def_GroundTheory_PAdicHodge_FundamentalSeqBCris
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b7.hex_66.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_AwayExistsSelf
import Theorems.hex_f1.hex_e3.Thm_PositivityTheory_LocInh_reg_eigen
import Theorems.hex_2b.hex_7a.Thm_P2M_PositivityTheory_LocInh_reg__CD_qB_38ee459d8035
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_67.hex_0e.Thm_GroundTheory_PAdicHodge_ACris_iotaB_algebraMap_padic
import Theorems.hex_d3.hex_11.Thm_GroundTheory_PAdicHodge_ACris_iotaB_galB
import Theorems.hex_7b.hex_52.Thm_GroundTheory_PAdicHodge_ACris_iotaB_injective
import Theorems.hex_07.hex_cb.Thm_GroundTheory_PAdicHodge_gal_smul_bDeRham_def
import Theorems.hex_f2.hex_71.Thm_P2M_PositivityTheory_LocInh__CD__B_71a353321193
import Theorems.hex_15.hex_99.Thm_PositivityTheory_LocInh_inv_galBdRField_eq


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {ε : PreTilt (normInteger ℂ_[l]) l} (hε : PreTilt.untilt ε = 1)
  (hζ : PreTilt.untilt ((_root_.frobeniusEquiv (PreTilt (normInteger ℂ_[l]) l) l).symm ε) ≠ 1)
set_option maxHeartbeats 1600000
namespace PositivityTheory.LocInh
theorem _root_.solution {K : IntermediateField ℚ_[l] (Om l)} (σ : Gal(PadicAlgCl l/K))
    {b : Per6.Bcris l} {c : ACris.BCris hε} (e : ACris.iotaB hε hζ c = ιCD l b) {q : ℚ_[l]}
    (hq : Per6.σB (σ.restrictScalars ℚ_[l]) b = qB l q * b) :
    ACris.galB hε σ c = algebraMap ℚ_[l] (ACris.BCris hε) q * c :=
  reg_eigen (ACris.iotaB_injective hε hζ) e (τ := Per6.σD (σ.restrictScalars ℚ_[l]))
    ((ACris.iotaB_galB hε hζ σ c).trans ((gal_smul_bDeRham_def σ _).trans
      (congrArg (fun f : Per6.BdR l ≃+* Per6.BdR l => f (ACris.iotaB hε hζ c))
        (inv_galBdRField_eq σ))))
    (ιCD_σB _ b) ((ACris.iotaB_algebraMap_padic hε hζ q).trans (reg_ιCD_qB q).symm) hq
end PositivityTheory.LocInh
