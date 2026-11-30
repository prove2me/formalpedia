-- Prove2me | solution 1 for GlobalTheory.HL.AbstractBound.ampSq_BBzero_eq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T01:38:12.173278+00:00
-- url     : https://prove2.me/submissions/5a80cda4-b2e0-480f-94a8-04e37813fe54

import Mathlib
import Definitions.hex_d8.hex_5a.Def_Formalism_SharpRestriction_CuspSpanNormBounds_IsTermOver
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_5b.hex_88.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_GgNone
import Definitions.hex_ca.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermExponentsNonnegAndDefectGroupBound
import Definitions.hex_ed.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NonzeroDefectHeightPowerAbsorbsConstants
import Definitions.hex_51.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_Equality
import Definitions.hex_ef.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_AmpSqLeHeightMulMass
import Definitions.hex_3c.hex_28.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_NotField
import Definitions.hex_09.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianLocalSumsEqConstMulCoordinateSumsStatement
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FramePairCoordinatesLocalHeightEqResidueCardStatement
import Definitions.hex_65.hex_40.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetAmplitudeBoundLocal
import Theorems.hex_3e.hex_6d.Thm_Formalism_MainNotions_S_Loc_Pt_cast_blocks
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
attribute [local simp] Formalism.MainNotions.S.Loc.Pt.cast_blocks



set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.HL GlobalTheory.HL.AbstractBound
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
namespace GlobalTheory.HL.AbstractBound
theorem _root_.solution (h : ∀ d Λ, S.IsTerm d Λ → S.BBzero d Λ) :
    S.ampSq S.BBzero = S.ampSq fun _ _ => True := by
  have : ∀ d, S.amp d (S.BBzero d) = S.amp d (fun _ => True) := by
    intro d
    unfold Frames.amp
    refine tsum_congr fun o => ?_
    by_cases H : S.IsTerm d o.out
    · simp [H, h _ _ H]
    · simp [H]
  simp only [Frames.ampSq, this]
end GlobalTheory.HL.AbstractBound
