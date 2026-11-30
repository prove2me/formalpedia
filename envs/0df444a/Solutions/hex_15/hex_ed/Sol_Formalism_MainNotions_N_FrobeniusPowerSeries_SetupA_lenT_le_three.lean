-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.lenT_le_three
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:31:33.460492+00:00
-- url     : https://prove2.me/submissions/cc824d98-2080-401f-8d9b-b671e83f1bc7

import Definitions.hex_29.hex_1c.Def_Formalism_SharpRestriction_LevelLetterCocycles_AdmBoundsBOfAdm
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Definitions.hex_7c.hex_c6.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_InvSubOneSqLeInv
import Definitions.hex_e3.hex_d1.Def_Formalism_SharpRestriction_LevelLetterCocycles_RepresentationCongruences_LenTLeThree
import Theorems.hex_f2.hex_17.Thm_Formalism_MainNotions_N_FrobeniusPowerSeries_SetupA_lenT_spec

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Classical
open Formalism Formalism.MainNotions Formalism.MainNotions.N Formalism.MainNotions.N.FrobeniusPowerSeries Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.ArcLiftingSetup Formalism.MainNotions.N.Ln17
variable {n : ℕ} [NeZero n] (th : ZMod n → Prop)
namespace Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
theorem _root_.solution (c : ZMod n) (hc : ¬ th (c + 1))
    (halt : ∀ i, ¬ (th i ∧ th (i + 1) ∧ th (i + 2))) : lenT th c ≤ 3 := by
  obtain ⟨-, -, -, hlt⟩ := lenT_spec th c hc
  by_contra hcon
  push_neg at hcon
  have a1 := hlt 1 le_rfl (by omega)
  have a2 := hlt 2 (by norm_num) (by omega)
  have a3 := hlt 3 (by norm_num) (by omega)
  apply halt (c - 2)
  have e3 : c - 2 = c - ((3:ℕ) : ZMod n) + 1 := by push_cast; ring
  have e2 : c - 2 + 1 = c - ((2:ℕ) : ZMod n) + 1 := by push_cast; ring
  have e1 : c - 2 + 2 = c - ((1:ℕ) : ZMod n) + 1 := by push_cast; ring
  refine ⟨?_, ?_, ?_⟩
  · rw [e3]; exact a3
  · rw [e2]; exact a2
  · rw [e1]; exact a1
end Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
