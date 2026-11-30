-- Prove2me | solution 1 for Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA.lenT_le_R
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:31:28.66023+00:00
-- url     : https://prove2.me/submissions/51d6b0d9-4865-4425-a758-fc07d5508130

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
theorem _root_.solution (c : ZMod n) (hc : ¬ th (c + 1)) (R : ℕ)
    (hone : ∀ i, ¬ ∀ u : ℕ, u < R → th (i + (u : ZMod n))) : lenT th c ≤ R := by
  obtain ⟨-, -, -, hlt⟩ := lenT_spec th c hc
  by_contra hcon
  push_neg at hcon
  apply hone (c - (R : ZMod n) + 1)
  intro u hu
  have hth := hlt (R - u) (by omega) (by omega)
  have e : c - (R : ZMod n) + 1 + (u : ZMod n) = c - ((R - u : ℕ) : ZMod n) + 1 := by
    rw [Nat.cast_sub hu.le]; ring
  rw [e]; exact hth
end Formalism.MainNotions.N.FrobeniusPowerSeries.SetupA
