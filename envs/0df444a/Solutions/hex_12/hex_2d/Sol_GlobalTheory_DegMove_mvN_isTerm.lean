-- Prove2me | solution 1 for GlobalTheory.DegMove.mvN_isTerm
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:30:52.577392+00:00
-- url     : https://prove2.me/submissions/6643ed5a-0760-490c-bf3f-6826afdbfc63

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_a4.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsHermFramePairNormalFormMovedByIsometry
import Theorems.hex_53.hex_85.Thm_GlobalTheory_DegMove_isUnimod_smul
import Theorems.hex_39.hex_f5.Thm_GlobalTheory_DegMove_mv_lead
import Theorems.hex_12.hex_ba.Thm_GlobalTheory_DegMove_mv_isAdm
import Theorems.hex_7a.hex_33.Thm_Formalism_H_dualEquiv_apply
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.H.dualEquiv_apply
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.DegMove
variable {K V : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] {H : HermSpace K V} {r : ℕ} {s : V ≃ₗ[K] V}
variable (hs : s ∈ isomGrp H) (N : NF H r)
namespace GlobalTheory.DegMove
theorem _root_.solution (g : ℕ) (Λ : Submodule (𝓞 K) V) : (mvN hs N).IsTerm g (s • Λ) ↔ N.IsTerm g Λ := by
  refine and_congr (and_congr (isUnimod_smul hs Λ) ?_) (mv_isAdm hs N.F N.F' Λ _)
  change IsFrame (mv hs N.F) _ N.aa ∧ IsFrame (mv hs N.F') _ N.aa ↔ _
  simp only [IsFrame, mv_lead]
end GlobalTheory.DegMove
