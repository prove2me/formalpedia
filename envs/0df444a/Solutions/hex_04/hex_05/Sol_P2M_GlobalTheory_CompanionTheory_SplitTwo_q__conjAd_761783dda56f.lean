-- Prove2me | solution 1 for P2M_GlobalTheory_CompanionTheory_SplitTwo_q__conjAd_761783dda56f
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-12-03T16:24:26.926248+00:00
-- url     : https://prove2.me/submissions/e11c343a-cbd1-48dc-9848-7164a8b78217

import Mathlib
import Definitions.hex_0a.hex_5b.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_QuotientVanishing_NonEllFlag
import Definitions.hex_f1.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_LcscAdelicUnitaryGroup
import Definitions.hex_47.hex_ad.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_T2SpaceFiniteAdeleRingCmField
import Theorems.hex_64.hex_89.Thm_GlobalTheory_CompanionTheory_SplitTwo_cV_conjAd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix MeasureTheory
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Tf.Loc PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.D4
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SplitTwo
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}
variable (v₁ v₂ : InfinitePlace E)
variable {v₁ v₂}
namespace GlobalTheory.CompanionTheory.SplitTwo
theorem _root_.solution (h : v₁ ≠ v₂) (x : Ad E) :
    q₃ (qAd h) (conjAd E x) = conjRest v₁ v₂ (q₃ (qAd h) x) :=
  Prod.ext (funext fun w => cV_conjAd w.1 x) rfl
end GlobalTheory.CompanionTheory.SplitTwo
