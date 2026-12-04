-- Prove2me | solution 1 for GlobalTheory.ObjExCompare.hyp_of_covers
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-12-03T23:03:54.610598+00:00
-- url     : https://prove2.me/submissions/7a719c35-a10f-40a0-bbf5-9513cb135b82

import Mathlib
import Definitions.hex_e5.hex_56.Def_Formalism_SharpRestriction_InertJacobiLevels_AsmIface
import Definitions.hex_9b.hex_3e.Def_Formalism_LocalToGlobal_GlobalTheory_IsResidueClassZero
import Definitions.hex_ce.hex_9c.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_ThinScalesIffHostBound
import Definitions.hex_8a.hex_a4.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_FewBadPrimes
import Definitions.hex_f9.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NcardPrimesOverOfStabilizer
import Definitions.hex_da.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_KitExOfHostWeightObj
import Definitions.hex_02.hex_04.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SamePointOfSameScale
import Definitions.hex_3e.hex_08.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ExistsRefill
import Definitions.hex_5f.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ObjOnNarrowOfObjectsExist
import Theorems.hex_82.hex_aa.Thm_GlobalTheory_ObjExCompare_fewBad_of_badOK

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ObjExCompare
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.Inhab Formalism.L2.GlobalTheoryTheory NumberField GlobalTheory.EX GlobalTheory.IndefiniteRowSideFullHecke.FewBadPrimes
variable {R : Ranks}
namespace GlobalTheory.ObjExCompare
theorem _root_.solution {w w' : Switch} (hw : w.Covers w') (eps Cb : ℝ) (he : 0 < eps) :
    ∃ x0 : ℝ, ∀ (C : FC) (C5 c6 : ℝ) (s : Scale) (R : Ranks) (H : Host R) (q0 : ℕ)
      (bs : R.A → R.A → R.A), s.eps = eps → x0 ≤ s.x →
      Hyp w' C C5 c6 Cb s R H q0 bs → Hyp w C (if w'.four then 4 else C5) c6 Cb s R H q0 bs := by
  obtain ⟨x0, h0⟩ := fewBad_of_badOK eps Cb he
  obtain ⟨-, -, -, w4, w5, w6, w7, w8, w9, w10, -⟩ := hw
  refine ⟨x0, fun C C5 c6 s R H q0 bs hs hx ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ =>
    ⟨a1, a2, ?_, fun h => a4 (w5 h), fun h => a5 (w6 h), fun h => a6 (w7 h), ?_, a8, fun h => a9 (w10 h)⟩⟩
  · split_ifs with h h'
    · rwa [if_pos (w4 h)] at a3
    · rwa [if_pos h'] at a3
    · rwa [if_neg h'] at a3
  · split_ifs with h
    · rwa [if_pos (w8 h)] at a7
    · split_ifs at a7 with h'
      · rw [a9 ((w9 h').resolve_left h)]
        exact h0 s R H hs hx a2.1.2.1.1 a7
      · exact a7
end GlobalTheory.ObjExCompare
