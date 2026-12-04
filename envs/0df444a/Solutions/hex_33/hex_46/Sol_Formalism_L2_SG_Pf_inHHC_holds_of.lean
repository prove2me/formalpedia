-- Prove2me | solution 1 for Formalism.L2.SG.Pf.inHHC_holds_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-12-03T14:10:52.031704+00:00
-- url     : https://prove2.me/submissions/b30a6ecd-257f-48ec-8c7c-7b382f96a8dd

import Mathlib
import Definitions.hex_4b.hex_89.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_FlagStabilizerTensors_PoincareConstantEq
import Definitions.hex_92.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHFinal
import Definitions.hex_fd.hex_27.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_WuDefiniteHolds
import Definitions.hex_f5.hex_43.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHLeaf
import Definitions.hex_02.hex_a4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_HermitianETransportInvariant
import Definitions.hex_bc.hex_cd.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHClosed
import Theorems.hex_97.hex_be.Thm_Formalism_L2_SG_Closed_fold_L2_first
import Theorems.hex_b5.hex_c5.Thm_Formalism_L2_SG_Closed_fold_L2_second
import Theorems.hex_93.hex_4b.Thm_Formalism_L2_SG_Closed_level_subgroup_properties
import Theorems.hex_de.hex_58.Thm_Formalism_L2_SG_PoincareInHH_Cut_foldReadyX_holds
import Theorems.hex_bb.hex_55.Thm_Formalism_L2_SG_PoincareInHH_Cut_inHH_of
import Theorems.hex_d9.hex_38.Thm_Formalism_L2_SG_PoincareInHH_Cut_level_subgroup_measurable
import Theorems.hex_af.hex_2b.Thm_Formalism_L2_SG_PoincareInHH_Cut_phProps_closed
import Theorems.hex_0e.hex_79.Thm_Formalism_L2_SG_PoincareInHH_Cut_poincare_well_defined


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.MainNotions.S Formalism.L2.SG.HidaSetting Formalism.L2.SG.PoincareInHH.PoincareSetting Formalism.L2.SG.PoincareInHH.Cut
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf
namespace Formalism.L2.SG.Pf
theorem _root_.solution (hS : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), KsetSplit X u)
    (hN : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), UnipotentConjugateInLevel X u)
    (hL : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), RatLevi X u)
    (hP : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word), PsiProd X u)
    (hFB : ∀ (D : D7) (X : HidaSetting D), FundBridge X)
    (hPM : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter), PserMeas X u hK)
    (hRph : ∀ (D : D7) (X : HidaSetting D) (u : D.what₂.Word) (hK : X.LevelSubgroupCharacter), PserRph X u hK)
    (hRF : ∀ (D : D7) (X : HidaSetting D), ArchimedeanConvolutionFixesInvariantL2 X) (hEF : ∀ (D : D7) (X : HidaSetting D), IdempotentFixesInvariantL2 X) :
    Formalism.L2.SG.Full.InHHC := by
  intro D X Y u hI hOK
  have hR := foldReadyX_holds X
  have hKL := Formalism.L2.SG.Closed.level_subgroup_properties X
  exact inHH_of X u Y.hK hR
    (@Formalism.L2.SG.Closed.fold_L2_first X.B.I.GA _ _ _ hR.1 hR.2.1 hR.2.2.1 _ hR.2.2.2.1 (X.B.I.muA X.B.μf)
      (@muA_isHaar' X.B.I X.B.μf X.B.sf X.B.haar))
    (@Formalism.L2.SG.Closed.fold_L2_second X.B.I.GA _ _ _ hR.1 hR.2.1 hR.2.2.1 _ hR.2.2.2.1 (X.B.I.muA X.B.μf)
      (@muA_isHaar' X.B.I X.B.μf X.B.sf X.B.haar))
    (hFB D X) hOK (phProps_closed X u Y.hK (hS D X u) (hN D X u) (hL D X u) (hP D X u))
    (poincare_well_defined X u Y.hK (hS D X u) (hN D X u)) (hPM D X u Y.hK) (hRph D X u Y.hK) hI (hRF D X) (hEF D X)
    hKL (level_subgroup_measurable X Y.hK hKL)
end Formalism.L2.SG.Pf
