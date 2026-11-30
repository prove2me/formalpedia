-- Prove2me | solution 1 for Formalism.MainNotions.LiftingTheory.lreg_reg_D
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-29T09:18:13.582487+00:00
-- url     : https://prove2.me/submissions/b6c6ab9d-7c6f-4c39-b4f4-227a8c0888a7

import Mathlib
import Definitions.hex_83.hex_c1.Def_Formalism_WachLatticeTwists_LagrangeExtensionCocycles_DualWByLettersExtended
import Definitions.hex_f9.hex_99.Def_Formalism_SharpRestriction_LevelLetterCocycles_FrobeniusPowUniformizerFactorisation
import Definitions.hex_92.hex_de.Def_Formalism_SharpRestriction_LevelLetterCocycles_CrystallineLiftingBounds
import Definitions.hex_f9.hex_89.Def_Formalism_SharpRestriction_LevelLetterCocycles_BaseChangePreservesUnitaryOf
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap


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
theorem _root_.solution (D : D7) (HW : HWOf D.loc) (F : FonOf D.loc D.locA HW) (l : ℕ) [Fact l.Prime] (K LL : FinExt l) :
    ∀ c : ↥(OL LL), ((((D.loc l).PD K).p : ℕ) : ↥(OL LL)) * c = 0 → c = 0 := by
  intro c hc
  rw [(D.loc l).PD_p K] at hc
  have hl : ((l : ℕ) : ↥(OL LL)) ≠ 0 := by
    intro h0
    have h1 : algebraMap ℤ_[l] ↥(OL LL) ((l : ℕ) : ℤ_[l]) = algebraMap ℤ_[l] ↥(OL LL) 0 := by
      rw [map_natCast, map_zero, h0]
    have h2 := zl_inj_O LL h1
    exact (Fact.out : l.Prime).ne_zero (by exact_mod_cast h2)
  exact (mul_eq_zero.1 hc).resolve_left hl
end Formalism.MainNotions.LiftingTheory
