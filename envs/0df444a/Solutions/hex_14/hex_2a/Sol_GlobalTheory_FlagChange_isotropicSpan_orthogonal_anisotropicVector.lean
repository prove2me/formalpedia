-- Prove2me | solution 1 for GlobalTheory.FlagChange.isotropicSpan_orthogonal_anisotropicVector
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-04T10:10:33.21522+00:00
-- url     : https://prove2.me/submissions/e2570bf8-ea05-43ed-80fe-97b823993660

import Mathlib
import Definitions.hex_c4.hex_6d.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AtBase
import Definitions.hex_c0.hex_6a.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_NGData
import Definitions.hex_cd.hex_d8.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_TupMUIndep
import Definitions.hex_50.hex_10.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_UnitriangularChangeRationalFlagIffRationalUnipot
import Theorems.hex_ba.hex_10.Thm_GlobalTheory_FlagChange_fvec_last
import Theorems.hex_b5.hex_49.Thm_GlobalTheory_FlagChange_X_orth_fvec
import Theorems.hex_3d.hex_b3.Thm_PI_FRS_fvec_last
import Theorems.hex_08.hex_44.Thm_PI_ScalarPairDr_W_fvec_last
import Theorems.hex_a3.hex_a5.Thm_PI_UnitaryGroupMassFormula_BetaLUniq_GN_fvec_last


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc Formalism.L2.SG.TermDef GlobalTheory.LocOver
open scoped Classical
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.FlagChange
variable {E : Type} [Field E] [NumberField E] [StarRing E] {S : HSpace E} {r : ℕ} {T : E}
namespace GlobalTheory.FlagChange
theorem _root_.solution (F : FlagG S r T) {x : S.V} (hx : x ∈ F.X) : S.hT x F.z = 0 := by
  rw [← fvec_last]; exact X_orth_fvec F hx _
end GlobalTheory.FlagChange
