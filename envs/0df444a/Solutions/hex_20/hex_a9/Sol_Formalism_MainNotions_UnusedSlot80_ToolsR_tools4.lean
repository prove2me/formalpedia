-- Prove2me | solution 1 for Formalism.MainNotions.UnusedSlot80.ToolsR.tools4
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T00:03:14.277777+00:00
-- url     : https://prove2.me/submissions/daa3699c-9f12-4aa2-bf64-ca036ca3545f

import Mathlib
import Definitions.hex_a9.hex_ee.Def_Formalism_SharpRestriction_LevelLetterCocycles_FiltrationSaturationKiller
import Definitions.hex_b3.hex_fb.Def_Formalism_SharpRestriction_LevelLetterCocycles_RingConditionOfDeltaInvariants
import Definitions.hex_5f.hex_35.Def_Formalism_SharpRestriction_LevelLetterCocycles_AnnihilatorGeneralOfRingCondition
import Definitions.hex_a3.hex_dc.Def_Formalism_SharpRestriction_LevelLetterCocycles_LemmasUnramifiedOfRingCondition
import Theorems.hex_ec.hex_3a.Thm_Formalism_MainNotions_UnusedSlot80_ToolsR_pS_sub
import Theorems.hex_68.hex_f5.Thm_P2M_Formalism_MainNotions_UnusedSlot80_ToolsR__pow_qP_0b1195e35a52

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.UnusedSlot80 Formalism.MainNotions.UnusedSlot80.ToolsR
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc PowerSeries
variable {G : Type} [Group G] [TopologicalSpace G] {Qp K₀ K : Type} [Field Qp] [Field K₀] [Field K]
    [Algebra Qp K₀] [Algebra Qp K] [Algebra K₀ K] [IsScalarTower Qp K₀ K]
    {B BdR : Type} [CommRing B] [CommRing BdR] [Algebra Qp B] [Algebra K₀ B] [IsScalarTower Qp K₀ B]
    [Algebra Qp BdR] [Algebra K₀ BdR] [Algebra K BdR] [IsScalarTower Qp K BdR]
    [IsScalarTower K₀ K BdR] [IsScalarTower Qp K₀ BdR]
    {PD : PeriodData G Qp K₀ K B BdR} {LL O : Type} [Field LL] [Algebra Qp LL] [TopologicalSpace LL]
    [CommRing O] [Algebra O LL] {v : AddValuation LL (WithTop ℚ)} {n : ℕ} {W : LocWach PD LL O v n}
open Formalism.MainNotions.WachCoordinates
namespace Formalism.MainNotions.UnusedSlot80.ToolsR
theorem _root_.solution (hR : RingP W) (s : ℕ) (hs : 1 ≤ s) :
    pS W s - ((PD.p : ℕ) : LetA O n) ∈ Ideal.span {qP W} := by
  rw [pS_sub]
  obtain ⟨a, ha⟩ := φpow_qP hR s hs
  rw [ha]
  exact Ideal.mul_mem_right _ _ (Ideal.mem_span_singleton_self _)
end Formalism.MainNotions.UnusedSlot80.ToolsR
