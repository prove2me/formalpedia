-- Prove2me | solution 1 for DiscreteGroups.T1.G.CP.lAbs_mul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-08T06:38:45.860337+00:00
-- url     : https://prove2.me/submissions/517dde59-5655-419f-9fb4-c190893a224c

import Definitions.hex_2e.hex_6c.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UniformInitialGrowth_InitBnd
import Definitions.hex_ca.hex_f1.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaCellCovers_ContinuousPA
import Definitions.hex_7e.hex_d2.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IsotropicMahlerBounds_LogAbsoluteWedges_OnlyIsotropic
import Definitions.hex_fa.hex_e7.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_LogAbsEqLogIdeleNorm
import Definitions.hex_a8.hex_23.Def_Development_DiscreteGroups_PiInvariants_CompactSupportTwists_CuspPairA
import Theorems.hex_6a.hex_97.Thm_GlobalTheory_CompanionTheory_LogAbs_logAbsBasic
import Theorems.hex_58.hex_cd.Thm_GlobalTheory_LFun_val_mul
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_be.hex_0d.Thm_PositivityTheory_Rg_BcB_D1_logAbsBasic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] GlobalTheory.LFun.val_mul



set_option autoImplicit false
set_option linter.all false
noncomputable section
open NumberField Matrix
open GlobalTheory.CuspRep GlobalTheory.CuspRep.CuspidalL2GL GlobalTheory.UnitaryBC GroundTheory.Global GroundTheory.Global.IdeleGroup GroundTheory.Automorphic
  GroundTheory.Automorphic.Reduction
open PositivityTheory.Rg.BcB PositivityTheory.Rg.Rs.JInitBnd
open DiscreteGroups DiscreteGroups.T1 DiscreteGroups.T1.G DiscreteGroups.T1.G.CP
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
namespace DiscreteGroups.T1.G.CP
theorem _root_.solution (x y : GA E n) : logAbs (x * y).val.det = logAbs x.val.det + logAbs y.val.det := by
  rw [Units.val_mul, Matrix.det_mul]
  exact (D1.logAbsBasic E).2.1 _ _ (Matrix.isUnits_det_units x) (Matrix.isUnits_det_units y)
end DiscreteGroups.T1.G.CP
