-- Prove2me | solution 1 for Formalism.L2.SG.LocalCountModules.AlgGSplit.splitH_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-4
-- created : 2026-11-29T09:31:21.055009+00:00
-- url     : https://prove2.me/submissions/68558269-e027-4453-baa2-d6c594c8e263

import Definitions.hex_68.hex_b6.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_FormSplitP
import Definitions.hex_87.hex_6b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_ThetaModuleTransport_HeadColumnCoordinates_UnitShiftSplitting_SecondCoeffSecondIdempotent
import Theorems.hex_08.hex_e9.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_splitH_symm_mk
import Theorems.hex_1c.hex_b1.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_firstComponent_smul
import Theorems.hex_c1.hex_ad.Thm_Formalism_L2_SG_LocalCountModules_AlgGSplit_secondComponent_smul


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Formalism.MainNotions.S.Loc Formalism.L2.SG.LsDatumA Formalism.L2.SG.LocalCountModules.LocCntCommon Formalism.L2.SG.LocalCountModules.ThetaMbe0GWork
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.LocalCountModules Formalism.L2.SG.LocalCountModules.AlgGSplit
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E] [MeasurableSpace E]
variable {M : Model F E} {g : SplitG M.L} {r : ℕ}
variable (hs : M.split = some g)
variable {T T' : F} {TT : M.R} {Zh Zh₁ Zh₂ : Matrix (Fin (r + 1)) (Fin (r + 1)) E}
  {Z Zσ Z₁ Z₂ Zσ₁ Zσ₂ : M.Mat (r + 1)}
namespace Formalism.L2.SG.LocalCountModules.AlgGSplit
theorem _root_.solution (h : GHyp M g T T' TT Zh Z Zσ) (a : M.L.O) (v : DG g Zh T T') (l w : Fin (r + 1) → M.R)
    (hv : splitH hs h v = ((QuotientAddGroup.mk l : DD1 hs Z TT), (QuotientAddGroup.mk w : DD1 hs Zσ TT))) :
    splitH hs h (a • v) = ((QuotientAddGroup.mk (dgR hs (c1 g a) • l) : DD1 hs Z TT),
      (QuotientAddGroup.mk (dgR hs (c2 g a) • w) : DD1 hs Zσ TT)) := by
  have hv' : v = (splitH hs h).symm ((QuotientAddGroup.mk l : DD1 hs Z TT),
      (QuotientAddGroup.mk w : DD1 hs Zσ TT)) := by rw [← hv, AddEquiv.symm_apply_apply]
  rw [hv', splitH_symm_mk, ← Submodule.Quotient.mk_smul, splitH_mk, firstComponent_smul, secondComponent_smul, map_add, map_add,
    firstComponent_iotaOne, firstComponent_iotaTwo, secondComponent_iotaOne, secondComponent_iotaTwo, add_zero, zero_add]
end Formalism.L2.SG.LocalCountModules.AlgGSplit
