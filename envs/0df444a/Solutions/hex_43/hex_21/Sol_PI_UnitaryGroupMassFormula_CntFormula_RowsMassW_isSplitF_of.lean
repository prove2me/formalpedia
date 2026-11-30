-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.isSplitF_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T12:54:17.839247+00:00
-- url     : https://prove2.me/submissions/cbef5155-904e-4b1e-9d36-b221f5b2f6a3

import Mathlib
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Definitions.hex_f5.hex_ed.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_HermFormShiftedVectorZero
import Theorems.hex_f5.hex_97.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_agg
import Theorems.hex_99.hex_1f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_e_mem_X
import Theorems.hex_71.hex_ac.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hT_f_xc
import Theorems.hex_a7.hex_c7.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_X
import Theorems.hex_4d.hex_5f.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_xc_mem_X
import Theorems.hex_cf.hex_7b.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_mem_span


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
    (hf : IsDualF F0 f) (hz : ∀ a, (VS D).hT (f a) F0.z = 0) (hok : AggOK F0 Λ f)
    (hu : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ) : IsSplitF F0 Λ f := by
  refine ⟨hf, hz, ?_⟩
  intro v hv
  have hy : ycL F0 f v ∈ Λ := hok v hv
  have hw : v - ycL F0 f v ∈ Λ := Submodule.sub_mem _ hv hy
  have hx : xcL F0 f (v - ycL F0 f v) ∈ Λ := xc_agg hok hu hw
  refine ⟨xcL F0 f (v - ycL F0 f v), v - ycL F0 f v - xcL F0 f (v - ycL F0 f v), ycL F0 f v,
    hx, xc_mem_X _, Submodule.sub_mem _ hw hx, ?_, ?_, hy, yc_mem_span _, by abel⟩
  · intro a
    rw [map_sub, map_sub, hT_e_yc hf, sub_self, zero_sub, hX_X F0 (e_mem_X F0 a) (xc_mem_X _), neg_zero]
  · intro a
    rw [map_sub, hT_f_xc hf, sub_self]
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
