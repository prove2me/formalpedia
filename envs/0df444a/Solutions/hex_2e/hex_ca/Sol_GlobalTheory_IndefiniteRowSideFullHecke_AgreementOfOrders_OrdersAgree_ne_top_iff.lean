-- Prove2me | solution 1 for GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders.OrdersAgree.ne_top_iff
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-6
-- created : 2026-11-29T17:07:00.304639+00:00
-- url     : https://prove2.me/submissions/1faea687-ae81-40fc-a9d6-cdd627401b02

import Mathlib
import Definitions.hex_32.hex_1e.Def_Formalism_LocalToGlobal_ProjectiveLattices_CompHt
import Definitions.hex_ba.hex_5b.Def_Formalism_LocalToGlobal_ProjectiveLattices_RegularityR2Quotient
import Definitions.hex_77.hex_39.Def_Development_AbelianVarietyTheory_BlockTheory_ExistenceTori_AgreementOfOrders

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders
open AlgebraicGeometry CategoryTheory Limits NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.T0 Formalism.L2.Pj
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}
  {Xo : Moduli Dw l} {c : Coeff l}
namespace GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders
namespace OrdersAgree
theorem _root_.solution {h : GenFrEx Xo c} {Z : Comp Xo c} {ord : WTZ E → AC Z → ℤ} {q : QPt Xo c}
    (hq : OrdersAgree h Z ord q) {a : (E →+* ℂ) × ℕ → ℕ} {n : ℕ} {f : Rul Xo c} (hf : f ∈ sec Xo c a n) :
    ordQ Xo c q f ≠ ⊤ ↔ evC h Z f ≠ 0 := by
  refine ⟨fun h1 h2 => h1 ((hq a n f hf).2 h2), fun h1 => ?_⟩
  rw [(hq a n f hf).1 h1]
  exact EReal.coe_ne_top _
end OrdersAgree
end GlobalTheory.IndefiniteRowSideFullHecke.AgreementOfOrders
