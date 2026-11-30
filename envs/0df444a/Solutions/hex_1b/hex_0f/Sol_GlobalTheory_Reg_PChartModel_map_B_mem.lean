-- Prove2me | solution 1 for GlobalTheory.Reg.PChartModel.map_B_mem
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-11-28T01:43:25.682798+00:00
-- url     : https://prove2.me/submissions/6df0c562-3e0c-42fe-a8fb-ee671e93804e

import Mathlib
import Definitions.hex_c4.hex_52.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_ModelAt
import Definitions.hex_94.hex_d8.Def_Formalism_LocalToGlobal_ProjectiveLattices_FrameCharts
import Definitions.hex_b4.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_RegularCharts_NotFamConstZero
import Theorems.hex_ec.hex_bf.Thm_Formalism_L2_Pj_IsEval_zero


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
theorem _root_.solution (P : PChart Xo c β) {L : Type} [Field L] [Algebra c.F L] (W : ValuationSubring L)
    (hO : ∀ a : O, algebraMap c.F L (β a) ∈ W) (e : P.Ω) (ψ : P.R e →ₐ[c.F] L)
    (hg : ∀ g : P.R e, (g : P.Ω) ∈ P.gens → ψ g ∈ W) {x : P.Ω} (hx : x ∈ P.B) :
    ψ ⟨x, mem_R_of_mem_B P e hx⟩ ∈ W := by
  induction hx using Subring.closure_induction with
  | mem y hy =>
    rcases hy with ⟨a, rfl⟩ | hy
    · have := ψ.commutes (β a)
      exact (this ▸ hO a : ψ (algebraMap c.F (P.R e) (β a)) ∈ W)
    · exact hg _ hy
  | zero => exact (map_zero ψ ▸ W.zero_mem : ψ 0 ∈ W)
  | one => exact (map_one ψ ▸ W.one_mem : ψ 1 ∈ W)
  | add x y hx hy ihx ihy =>
    have := W.add_mem _ _ ihx ihy
    rwa [← map_add] at this
  | neg x hx ih =>
    have := W.neg_mem _ ih
    rwa [← map_neg] at this
  | mul x y hx hy ihx ihy =>
    have := W.mul_mem _ _ ihx ihy
    rwa [← map_mul] at this
end GlobalTheory.Reg.PChartModel
