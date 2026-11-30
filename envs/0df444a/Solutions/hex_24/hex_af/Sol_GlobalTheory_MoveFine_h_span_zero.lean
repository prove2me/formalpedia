-- Prove2me | solution 1 for GlobalTheory.MoveFine.h_span_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-25T08:06:07.255912+00:00
-- url     : https://prove2.me/submissions/9fad5aa3-6a01-42fe-9a70-36a18e679646

import Mathlib
import Definitions.hex_12.hex_a6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_FractionFieldToGenericStalkAlgebraMapEq
import Definitions.hex_7e.hex_95.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsHermND
import Definitions.hex_00.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ComplementReferenceCompactSubgroup
import Definitions.hex_c5.hex_b6.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_Cint
import Definitions.hex_cf.hex_db.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NoLeak
import Definitions.hex_bb.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsPrincipalIdealRingOfHenselian
import Definitions.hex_d1.hex_86.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_BasisOfIsCompl
import Definitions.hex_5b.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HermitianDoubleCosetTermBasicFactsStatement
import Definitions.hex_14.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TermExponentsNonnegAndDefectGroupBoundStatement
import Definitions.hex_40.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EichlerLatticeLocallyConstantDataStatement
import Definitions.hex_50.hex_37.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsFineSubgroupMovesAtLattice
import Theorems.hex_06.hex_1b.Thm_GlobalTheory_MoveFine_h_add_l
import Theorems.hex_45.hex_d0.Thm_GlobalTheory_MoveFine_h_smul_l
import Theorems.hex_0f.hex_48.Thm_GlobalTheory_MoveFine_h_zero_l
import Theorems.hex_64.hex_c7.Thm_GlobalTheory_MoveFine_h_add_r
import Theorems.hex_5a.hex_c0.Thm_GlobalTheory_MoveFine_h_smul_r
import Theorems.hex_38.hex_6e.Thm_GlobalTheory_MoveFine_h_zero_r

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IdxInt MeasureTheory
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.MoveFine
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
variable {E : Type} [CommRing E] [Algebra F E] [TopologicalSpace E]
variable {L : LocE F E} {r k : ℕ} (S : Frames L r k)
namespace GlobalTheory.MoveFine
theorem _root_.solution (s t : Set S.V) (hst : ∀ x ∈ s, ∀ y ∈ t, S.h x y = 0) :
    ∀ x ∈ Submodule.span E s, ∀ y ∈ Submodule.span E t, S.h x y = 0 := by
  intro x hx y hy
  induction hx using Submodule.span_induction with
  | mem x hx =>
    induction hy using Submodule.span_induction with
    | mem y hy => exact hst x hx y hy
    | zero => exact h_zero_r S _
    | add a b _ _ ha hb => rw [h_add_r, ha, hb, add_zero]
    | smul c a _ ha => rw [h_smul_r, ha, mul_zero]
  | zero => exact h_zero_l S _
  | add a b _ _ ha hb => rw [h_add_l, ha, hb, add_zero]
  | smul c a _ ha => rw [h_smul_l, ha, mul_zero]
end GlobalTheory.MoveFine
