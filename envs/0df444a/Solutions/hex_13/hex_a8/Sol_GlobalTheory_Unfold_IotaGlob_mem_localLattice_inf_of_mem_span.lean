-- Prove2me | solution 1 for GlobalTheory.Unfold.IotaGlob.mem_localLattice_inf_of_mem_span
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-12-04T11:57:53.634514+00:00
-- url     : https://prove2.me/submissions/b703612a-ffe3-4ea7-90ba-9eef12d57877

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_6a.hex_62.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrthogonalProjCommComplementUnitary
import Definitions.hex_ad.hex_ef.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocFacts
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_67.hex_16.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_GlobalConditionOfLocalAgreement
import Definitions.hex_98.hex_31.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_GlobalGraphEqOfLocalIotaAgree
import Theorems.hex_8a.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_HLatOps_Iso_fg
import Theorems.hex_73.hex_43.Thm_Formalism_L2_SG_Pf_locSatC_holds
import Theorems.hex_cf.hex_d0.Thm_Formalism_MainNotions_BridgeLemma_LocGen_span


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Classical ENNReal Pointwise
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.Unfold GlobalTheory.Unfold.IotaGlob
namespace GlobalTheory.Unfold.IotaGlob
theorem _root_.solution : ∀ (D : D7) (Z : LocDat D) (p : PlF D) (U : Submodule D.host.E (VS D).V) (Λ : LV D),
    Submodule.IsLattice D.host.E Λ → ∀ y ∈ lattice₂ D Z.M p Λ,
    y ∈ Submodule.span (D.s.atP p).Ep (baseChange₂ D p '' (U : Set (VS D).V)) → y ∈ lattice₂ D Z.M p (Λ ⊓ toO (VS D) U) := by
  intro D Z p U Λ h y hy hs
  have e := Formalism.L2.SG.Pf.locSatC_holds D Z p Λ U h.fg
  exact (Set.ext_iff.1 e y).2 ⟨hy, hs⟩
end GlobalTheory.Unfold.IotaGlob
