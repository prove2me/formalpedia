-- Prove2me | solution 1 for GlobalTheory.CompScale.exists_nat_smul_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-18T12:15:32.631784+00:00
-- url     : https://prove2.me/submissions/fd050a66-41d2-4434-850f-d615ccda6f8f

import Mathlib
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_50.hex_a7.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_LocClosed
import Definitions.hex_29.hex_90.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLatticeLocalGlobalPrinciple
import Definitions.hex_db.hex_46.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LocalOrbitLatticesInfFrameSpanEq
import Definitions.hex_c3.hex_56.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TotallyPositiveOrthogonalOfTwoFlagExtendedSpacesStatement
import Definitions.hex_7a.hex_70.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_OrthogonalDecompositionLocalNondegenerateStatement
import Definitions.hex_c7.hex_99.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_CompletionLatticeInfOrthEqOrthPartStatement
import Definitions.hex_2b.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsNatSmulMemOfMemSpan
import Definitions.hex_9f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasedFlagPairLatticeContainment
import Theorems.hex_1e.hex_3a.Thm_GlobalTheory_HL_Glue_exists_nat_smul_mem
import Theorems.hex_85.hex_12.Thm_GlobalTheory_NatSmulMemOfSpan_exists_nat_smul_mem
import Theorems.hex_5f.hex_c4.Thm_GlobalTheory_NatSmulMem_exists_nat_smul_mem


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical ENNReal
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.HidaSetting Formalism.L2.SG.TermOp Formalism.L2.SG.Full Formalism.L2.SG.RowsConc Formalism.L2.SG.NGData Formalism.L2.SG.TermLoc GlobalTheory.Unfold
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompScale
variable {D : D7}
namespace GlobalTheory.CompScale
theorem _root_.solution (Λ : LV D) (hΛ : Submodule.IsLattice D.host.E Λ) (v : (VS D).V) :
    ∃ n : ℕ, 0 < n ∧ (n : D.host.E) • v ∈ Λ := by
  first
  | exact @_root_.GlobalTheory.NatSmulMemOfSpan.exists_nat_smul_mem
  | exact _root_.GlobalTheory.NatSmulMemOfSpan.exists_nat_smul_mem
  | (apply _root_.GlobalTheory.NatSmulMemOfSpan.exists_nat_smul_mem <;> assumption)
  | (intros; apply _root_.GlobalTheory.NatSmulMemOfSpan.exists_nat_smul_mem <;> assumption)
  | (intros; apply @_root_.GlobalTheory.NatSmulMemOfSpan.exists_nat_smul_mem <;> first | assumption | infer_instance)
  | (intros; exact _root_.GlobalTheory.NatSmulMemOfSpan.exists_nat_smul_mem ..)
end GlobalTheory.CompScale
