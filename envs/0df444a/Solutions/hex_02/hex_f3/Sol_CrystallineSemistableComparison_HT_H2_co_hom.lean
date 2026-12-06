-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.H2.co_hom
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-12-05T18:44:59.499568+00:00
-- url     : https://prove2.me/submissions/abd08afc-fa91-4e6c-9d95-0f3dfa001e7c

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_14.hex_05.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedPullPd
import Definitions.hex_9e.hex_bb.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_CechPairings_Imports
import Definitions.hex_da.hex_5f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_Same
import Definitions.hex_83.hex_e4.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_GammaIndependence_PullRId
import Definitions.hex_df.hex_a2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_CompId
import Theorems.hex_44.hex_8c.Thm_CrystallineSemistableComparison_HT_H2_aCo
import Theorems.hex_c5.hex_13.Thm_CrystallineSemistableComparison_HT_H2_ACo_hom


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.H2
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K}
namespace CrystallineSemistableComparison.HT.H2
theorem _root_.solution (hC : CoEx l K) (hμ : HomMu l K) {m m' : ℕ} {L : Lv Y m} {L' : Lv Y m'} {sΛ : Y.Λ →+* Y.Λ}
    {sn : ∀ n, Y.R n →+* Y.R n} {sC : ℂ_[l] →+* ℂ_[l]} {c : ℂ_[l]} (h : LHom L L' sΛ sn sC c) {M N : Model l K} (hM : M.Sm) (hN : N.Sm)
    (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p) {r : ℕ} (j : ℕ) (hr : r < m') (w : HG (L.QB N) r j) (a : ℕ)
    (φ : Module.Dual K (Hdg M.q a j)) :
    coL L' M r j (h.fW u hu r j w) a φ =
      c ^ (r - a) * sC (coL L N r j w a (φ ∘ₗ pullH (Model.genMap u hu) (Model.genMap_q u hu) a j)) := by
  have := (aCo hC L hN j (hr.trans_le h.le)).hom (aCo hC L' hM j hr) le_rfl sC h.θ h.oB (h.fW u hu r j)
    (fun a => pullH (Model.genMap u hu) (Model.genMap_q u hu) a j) (fun a => h.cB ^ (r - a)) (fun a _ y => hμ h u hu a r j y) w a φ
  rw [map_pow, h.θc] at this
  exact this
end CrystallineSemistableComparison.HT.H2
