-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.hstr_CompleteA_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-11-29T11:18:49.812051+00:00
-- url     : https://prove2.me/submissions/cd292772-aa7b-40a1-ac59-f3be15c1f9c4

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_0a.hex_a7.Thm_Formalism_MainNotions_LiftingTheory_hstr_ps_complete
import Theorems.hex_7b.hex_6d.Thm_Formalism_MainNotions_LiftingTheory_hstra_complete
import Theorems.hex_b4.hex_04.Thm_Formalism_MainNotions_LiftingTheory_phib_OL_complete
import Theorems.hex_27.hex_96.Thm_Formalism_MainNotions_LiftingTheory_uniformizer_ring_and_module_clauses


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LiftingTheory
open Formalism.WeaklyAdmissibleFiltrations Formalism.BasicNotions Formalism.BasicNotions.Loc
namespace Formalism.MainNotions.LiftingTheory
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (a9 : adm9 D HW F) (l : ℕ) [Fact l.Prime] (K : FinExt l) (s : ℕ)
    (LL : FinExt l) (h : Good K s LL) (hA : CaseA ((HW l).W K s LL h))
    (T : LocLat ↥(GK K) ℚ_[l] ↥LL.1 ↥(OL LL)) (hT : IsCrys ((D.loc l).PD K) T.ρ) :
    lifta_Complete ((HW l).W K s LL h) T := by
  have hO : IsAdicComplete (Ideal.span {((((D.loc l).PD K).p : ℕ) : ↥(OL LL))}) ↥(OL LL) := by
    rw [(D.loc l).PD_p K]
    exact phib_OL_complete LL
  have hR : IsAdicComplete (maximalIdealPowerSeries ↥(OL LL) ((D.loc l).PD K).p) (PowerSeries ↥(OL LL)) :=
    hstr_ps_complete _
  obtain ⟨h9, hm⟩ := uniformizer_ring_and_module_clauses _ (a9 l K s LL h) hA T hT
  exact hstra_complete _ h9 T hm
end Formalism.MainNotions.LiftingTheory
