-- Prove2me | solution 1 for GlobalTheory.CompanionTheory.LocCmp.H_succ_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-03T19:04:57.008831+00:00
-- url     : https://prove2.me/submissions/4c686362-e253-4730-91ee-0d3080b70586

import Mathlib
import Definitions.hex_cd.hex_3d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_LocalisationLadders_CriterionTruncation
import Definitions.hex_2c.hex_e9.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_PerfectoidPullbacks_Coords
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_ed.hex_7d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiltrationCriticalComparisonMapStatement
import Definitions.hex_c3.hex_8e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MapHBijOfRes
import Theorems.hex_7c.hex_9f.Thm_CrystallineSemistableComparison_P_cls_surj
import Theorems.hex_63.hex_f6.Thm_CrystallineSemistableComparison_Pb_Cut_frame_shift_domain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] CrystallineSemistableComparison.Pb.Cut.frame_shift_domain



set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory CrystallineSemistableComparison CrystallineSemistableComparison.Pb
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.LocCmp
variable {R : Type} [CommRing R]
namespace GlobalTheory.CompanionTheory.LocCmp
theorem _root_.solution {K : Cx.{1} R} {M : Type} [AddCommGroup M] [Module R M] {ε : M →ₗ[R] K.X 0} (h : K.ResUpTo 1 ε) (n : ℕ)
    (x : K.H (n + 1)) : x = 0 := by
  obtain ⟨u, hu, rfl⟩ := (CrystallineSemistableComparison.P.cls_surj K (n + 1)).1 x
  rw [(CrystallineSemistableComparison.P.cls_surj K (n + 1)).2.1]
  obtain ⟨y, hy⟩ := h.2.2.2 n u hu
  exact ⟨y, by simpa using hy⟩
end GlobalTheory.CompanionTheory.LocCmp
