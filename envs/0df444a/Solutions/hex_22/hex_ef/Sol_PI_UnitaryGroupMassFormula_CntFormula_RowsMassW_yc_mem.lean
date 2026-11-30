-- Prove2me | solution 1 for PI.UnitaryGroupMassFormula.CntFormula.RowsMassW.yc_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T15:47:52.20508+00:00
-- url     : https://prove2.me/submissions/08668586-c818-420d-9169-3ebdd709d2fe

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_StabFSymmMemPerp
import Definitions.hex_90.hex_bf.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_CountingFormula_RowClassOfSplit
import Theorems.hex_cf.hex_7b.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_yc_mem_span
import Theorems.hex_23.hex_de.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hX_yc
import Theorems.hex_1c.hex_38.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hperpf_span
import Theorems.hex_f6.hex_04.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_hspan_span
import Theorems.hex_9f.hex_a2.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_mem_dual_iff
import Theorems.hex_b7.hex_f4.Thm_PI_UnitaryGroupMassFormula_CntFormula_RowsMassW_int_of_unimod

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
theorem _root_.solution {Λ₁ Λ₂ : Submodule (𝓞 D.host.E) (VS D).V} {f₂ : Fin D.R.rS → (VS D).V}
    (hs : IsSplitF F0 Λ₂ f₂) (hu₁ : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ₁)
    (hu₂ : Formalism.HermitianLatticesTheory.IsUnimodular (VS D).hT Λ₂) (hX : ∀ x, x ∈ Λ₂ → x ∈ F0.X → x ∈ Λ₁)
    {w : (VS D).V} (hw : w ∈ Λ₁) : ycL F0 f₂ w ∈ Λ₂ := by
  have h : Formalism.HermitianLatticesTheory.dual (VS D).hT Λ₂ = Λ₂ := hu₂
  rw [← h, mem_dual_iff]
  intro l hl
  obtain ⟨x, u, y, hxΛ, hxX, _, _, huf, _, hyS, rfl⟩ := hs.2.2 l hl
  rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, hX_yc hs.1 hxX,
    hperpf_span huf (yc_mem_span w), hspan_span hs.1 hyS (yc_mem_span w), add_zero, add_zero]
  exact int_of_unimod hu₁ (hX x hxΛ hxX) hw
end PI.UnitaryGroupMassFormula.CntFormula.RowsMassW
