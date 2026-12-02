-- Prove2me | solution 1 for ReciprocityTheory.ChartRestriction.G.I2.Col.uQ_eq_zero
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-02T11:36:35.133253+00:00
-- url     : https://prove2.me/submissions/2db133fd-25c2-410f-9772-60e4884deeb6

import Definitions.hex_71.hex_1c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_TranslationZeroModeLift
import Definitions.hex_8d.hex_0f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_SquareIntegrability_UQEqZero
import Theorems.hex_d2.hex_9d.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_uQ_out
import Theorems.hex_8e.hex_7c.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_inner_uc
import Theorems.hex_bf.hex_e4.Thm_ReciprocityTheory_ChartRestriction_G_I2_Col_mem_Ip


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory ReciprocityTheory.ChartRestriction ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.I2
open Complex NumberField
open scoped InnerProductSpace
noncomputable section
open ReciprocityTheory.ChartRestriction.G.I2.Col
variable {E : Type} [Field E] [NumberField E]
variable {X : PT E} {I : Submodule ℤ (Vsp X.dim)}
namespace ReciprocityTheory.ChartRestriction.G.I2.Col
theorem _root_.solution {c : Qc X I} (h : uQ X I c = 0) : c = 0 := by
  have hγ : ((Quotient.out c : X.L) : Vsp X.dim) ∈ Ip X I := by
    rw [mem_Ip]
    refine ⟨(Quotient.out c).2, fun a ha => ?_⟩
    rw [← inner_uc (IR I) _ a (Submodule.subset_span ha), ← uQ_out, h, inner_zero_left]
  have e : (Submodule.Quotient.mk (Quotient.out c) : Qc X I) = c := Quotient.out_eq c
  rw [← e]
  exact (Submodule.Quotient.mk_eq_zero _).2 hγ
end ReciprocityTheory.ChartRestriction.G.I2.Col
