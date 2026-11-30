-- Prove2me | solution 1 for LateralTheory.EWeil.Gys.goal_of
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T19:31:58.721535+00:00
-- url     : https://prove2.me/submissions/b3d2ecf8-e02f-49e1-bc80-e6a578f84e4b

import Definitions.hex_f1.hex_da.Def_Development_EtaleCohomology_WeilConjectures_FermatCount
import Definitions.hex_9b.hex_ab.Def_Development_EtaleCohomology_WeilConjectures_GysinSeqCut
import Theorems.hex_8e.hex_65.Thm_LateralTheory_EWeil_Gys_bc_comm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC GlobalTheory.Et
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Sp)
open LateralTheory LateralTheory.EWeil LateralTheory.EWeil.Gys
namespace LateralTheory.EWeil.Gys
theorem _root_.solution (h1 : FinPart) (h2 : GysinTw) (h3 : LimExact) : GysinSeq := by
  intro hB l _ k _ _ hl e r X Z _ p ι U hι hp hZ hU
  obtain ⟨a1, a2⟩ := h1 hB l k hl e r p ι U hι hp hZ hU
  refine ⟨a1, a2, fun fX fZ Ω _ _ _ σ hσ => ?_⟩
  have fU := (a1 fZ).1 fX
  obtain ⟨g, δ, e1, e2, e3, c1, c2⟩ := h2 hB l k hl e r p ι U hι hp hZ hU Ω σ hσ
  refine ⟨fun a b h => (g a b h).hq, fun b a h => (δ b a h).hq,
    fun a b h => h3 l (g a b h) (Tower.pull l _ b 0) (fun c => fZ Ω c a 0) (e1 a b h),
    fun b a h => h3 l (Tower.pull l _ b 0) (δ b a h) (fun c => fX Ω c b 0) (e2 b a h),
    fun b a h => h3 l (δ b a h) (g a (b + 1) h) (fun c => fU Ω c b 0) (e3 b a h), fun a b h x => ?_, fun b a h x => ?_⟩
  · exact bc_comm (g a b h).hl (galHl l Ω p b 0 σ⁻¹) (galHl l Ω (ι ≫ p) a 0 σ⁻¹) (g a b h).hl _ _
      (fun y => Subtype.ext (funext fun c => c1 a b h c (y.1 c))) x
  · exact bc_comm (galHl l Ω (U.ι ≫ p) b 0 σ⁻¹) (δ b a h).hl (δ b a h).hl (galHl l Ω (ι ≫ p) a 0 σ⁻¹) _ _
      (fun y => Subtype.ext (funext fun c => c2 b a h c (y.1 c))) x
end LateralTheory.EWeil.Gys
