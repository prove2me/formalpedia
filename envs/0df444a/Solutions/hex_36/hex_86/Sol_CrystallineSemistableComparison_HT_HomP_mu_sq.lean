-- Prove2me | solution 1 for CrystallineSemistableComparison.HT.HomP.mu_sq
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:46:57.258178+00:00
-- url     : https://prove2.me/submissions/94466a27-c290-4041-a66f-fd0e1aba1391

import Mathlib
import Definitions.hex_58.hex_0f.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_SmulMorPull
import Definitions.hex_a5.hex_3e.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_NmAMem
import Theorems.hex_11.hex_9f.Thm_CrystallineSemistableComparison_Auxfb_hom_ext
import Theorems.hex_7e.hex_9f.Thm_CrystallineSemistableComparison_HT_HomP_genB
import Theorems.hex_03.hex_ce.Thm_Formalism_Per6_Loc2_hom_ext
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm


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
set_option linter.unusedVariables false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.LogCris DividedPowers
open CrystallineSemistableComparison CrystallineSemistableComparison.HT CrystallineSemistableComparison.HT.HomP
open Pb
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
  {Y : CB l K} {m m' : ℕ} {L : Lv Y m} {L' : Lv Y m'} {sΛ : Y.Λ →+* Y.Λ} {sn : ∀ n, Y.R n →+* Y.R n}
  {sC : ℂ_[l] →+* ℂ_[l]} {c : ℂ_[l]} (h : LHom L L' sΛ sn sC c) {M N : Model l K} (u : M.X ⟶ N.X) (hu : u ≫ N.p = M.p)
namespace CrystallineSemistableComparison.HT.HomP
theorem _root_.solution (a r j : ℕ) (y : Hdg N.q a j) :
    h.fW u hu r j (L.μ N a r j y) = h.cB ^ (r - a) • L'.μ M a r j (pullH (Model.genMap u hu) (Model.genMap_q u hu) a j y) :=
  genB (kS L.γB N.q (L.QB N)) ((h.nmW u hu).smor _ _ (h.nmW_mem u hu)) (smS (Model.genMap u hu) (Model.genMap_q u hu))
    (kS L'.γB M.q (L'.QB M)) (L.tB ^ (r - a)) (h.cB ^ (r - a)) (L'.tB ^ (r - a)) (fun k => (h.oB k).symm)
    (by rw [map_pow h.sB, h.t, mul_pow]) ⟨muEta h u hu, fun T T' f => hom_ext rfl⟩ (fun _ _ => rfl) _ _ _ _ _ _ _ _ j y
end CrystallineSemistableComparison.HT.HomP
