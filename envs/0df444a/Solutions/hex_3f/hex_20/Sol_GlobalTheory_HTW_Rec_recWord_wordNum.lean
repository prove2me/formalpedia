-- Prove2me | solution 1 for GlobalTheory.HTW.Rec.recWord_wordNum
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T03:19:44.763529+00:00
-- url     : https://prove2.me/submissions/9d6f24e5-7919-46d7-887a-5d657adb4aac

import Mathlib
import Definitions.hex_39.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_NotDvdCondN
import Definitions.hex_4d.hex_6a.Def_Formalism_LocalRingCardinality_RankBoundMonotoneInDimension
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_8b.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_RoundedSizesSumLePageHeight
import Definitions.hex_09.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_PageWordSEtaM
import Definitions.hex_03.hex_54.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualOrbitPageWordThickOrStatement
import Definitions.hex_1c.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordLetterEqPageWordStatement
import Definitions.hex_69.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_MaxSizeAtNonThickPlaceLeParametersWindowEndsStatement
import Definitions.hex_0e.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TwistedDualSizeWordParams
import Theorems.hex_6a.hex_37.Thm_GlobalTheory_HTW_bHat_add_etaHat_add_sHat_le_hPage
import Theorems.hex_8d.hex_28.Thm_GlobalTheory_HTW_pageWord_S_eta_m
import Theorems.hex_cc.hex_24.Thm_GlobalTheory_T_maxSizeAtNonThickPlace_le_windowEnds
import Theorems.hex_02.hex_a9.Thm_GlobalTheory_T_twistedDualOrbitPageWord_thickOr
import Theorems.hex_cf.hex_28.Thm_GlobalTheory_T_twistedDualSizeWord_letter_eq_pageWord


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.HTW GlobalTheory.HTW.Rec Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.FrobeniusOrbits
open GlobalTheory GlobalTheory.HTW GlobalTheory.HTW.Rec
namespace GlobalTheory.HTW.Rec
theorem _root_.solution : ∀ {D : D7} (L : SizeData₂ D) (C : ℝ) (j : Fin D.R.m) (ε : ℤˣ) {n : ℕ}
    (g : ZMod n → D.R.GG) (ψ : D.R.GG), Roomy L C → IsOrbit g ψ → WordNum L (recWord L j ε g) := by
  intro D L C j ε n g ψ hR hO
  obtain ⟨rfl, hg⟩ := hO
  generalize g 0 = τ at hg
  obtain rfl : g = letter τ ψ := funext hg
  have hsm := pageWord_S_eta_m L j ε τ ψ
  refine ⟨?_, ?_, ?_, hsm.1, hsm.2.1, rfl⟩
  · intro a
    obtain ⟨hsz, -, -, hth⟩ := GlobalTheory.T.twistedDualSizeWord_letter_eq_pageWord L C j ε τ ψ hR a
    rcases GlobalTheory.T.twistedDualOrbitPageWord_thickOr L C j ε τ ψ hR a with h | h
    · exact Or.inl (hth.2 h)
    · refine Or.inr ?_
      have h' : (((recWord L j ε (letter τ ψ)).sz a : ℕ) : ℤ) ≤ ((wHat D : ℕ) : ℤ) := by
        rw [hsz]; exact h
      exact_mod_cast h'
  · have h := bHat_add_etaHat_add_sHat_le_hPage L C hR
    exact h
  · exact (GlobalTheory.T.maxSizeAtNonThickPlace_le_windowEnds L).2
end GlobalTheory.HTW.Rec
