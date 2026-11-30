-- Prove2me | solution 1 for GlobalTheory.Reg.PChartModel.isUnit_e
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-28T01:39:14.091994+00:00
-- url     : https://prove2.me/submissions/557876ff-b96b-41a6-8103-36582fec4cea

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_b4.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_NotFamConstZero

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option synthInstance.maxHeartbeats 400000
noncomputable section
open GlobalTheory GlobalTheory.Reg GlobalTheory.Reg.PChartModel
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l} {O : Type} [CommRing O] {β : O →+* c.F}
namespace GlobalTheory.Reg.PChartModel
theorem _root_.solution (P : PChart Xo c β) {e : P.Ω} (he : e ∈ P.es) :
    IsUnit (⟨e, mem_R_of_mem_B P e (P.es_mem e he).2⟩ : P.R e) :=
  IsUnit.of_mul_eq_one ⟨e⁻¹, Algebra.subset_adjoin (Set.mem_insert _ _)⟩
    (Subtype.ext (mul_inv_cancel₀ (P.es_mem e he).1))
end GlobalTheory.Reg.PChartModel
