-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.perp_sub_xc
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-7
-- created : 2026-11-28T15:33:24.812669+00:00
-- url     : https://prove2.me/submissions/2c865af5-b771-4962-9e0c-0549f6eb8be5

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_d6.hex_34.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_X_le_perp
import Theorems.hex_f3.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_of_span
import Theorems.hex_1f.hex_b1.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_of_perpf
import Theorems.hex_a1.hex_ac.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_of_perp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Module Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.BasicNotions Formalism.L2.SG.CntLocal
open Classical
noncomputable section
open PI PI.UnitaryGroupMassFormula PI.UnitaryGroupMassFormula.CntFormula PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {T : D.host.E} (F0 : FlagG (VS D) D.R.rS T)
variable {F0}
namespace PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
theorem _root_.solution {Λ : Submodule (𝓞 D.host.E) (VS D).V} {f : Fin D.R.rS → (VS D).V}
    (hs : IsSplitF F0 Λ f) {w : (VS D).V} (hw : w ∈ Λ) (hwp : w ∈ perpS (VS D) F0.X) :
    w - xcL F0 f w ∈ Λ ∧ (∀ a, (VS D).hT (F0.e a) (w - xcL F0 f w) = 0) ∧
      ∀ a, (VS D).hT (f a) (w - xcL F0 f w) = 0 := by
  obtain ⟨x, u, y, _, hxX, huΛ, hue, huf, _, hyS, rfl⟩ := hs.2.2 w hw
  have hup : u ∈ perpS (VS D) F0.X := mem_perp_of F0 hue
  have hyp : y ∈ perpS (VS D) F0.X := by
    have e : y = x + u + y - x - u := by abel
    rw [e]
    exact Submodule.sub_mem _ (Submodule.sub_mem _ hwp (X_le_perp F0 hxX)) hup
  have hy0 : y = 0 := by rw [← yc_of_span hs.1 hyS, yc_of_perp hyp]
  subst hy0
  have e : x + u + 0 - xcL F0 f (x + u + 0) = u := by
    rw [add_zero, map_add, xc_of_X hs.1 hxX, xc_of_perpf huf]
    abel
  rw [e]
  exact ⟨huΛ, hue, huf⟩
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
