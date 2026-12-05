-- Prove2me | solution 1 for P2M_CrystallineSemistableComparison_GlueB__f_surj_e697d55fa804
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-5
-- created : 2026-12-04T22:54:07.769581+00:00
-- url     : https://prove2.me/submissions/dc1f5737-1a1e-4ea5-8741-5ffafb2db075

import Mathlib
import Definitions.hex_5b.hex_b2.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_BocksteinBaseChangeP
import Definitions.hex_06.hex_6d.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_LimSurjFil
import Definitions.hex_6c.hex_23.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_ExistsEpsPeriodTUnit
import Definitions.hex_56.hex_98.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AdicTorsionCup_PrimOfOver
import Definitions.hex_51.hex_44.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_ZariskiEtaleLifting_PropsA
import Definitions.hex_3e.hex_aa.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_BocksteinBaseChange_AtlasGroupActions_AtlasOf
import Theorems.hex_db.hex_4a.Thm_P2M_CrystallineSemistableComparison_GlueB__atlas_of_6fb9db24c9c2
import Theorems.hex_15.hex_02.Thm_CrystallineSemistableComparison_GlueBE_exists_eps_period_t_unit
import Theorems.hex_fe.hex_3c.Thm_CrystallineSemistableComparison_GlueBL_lim_surj_fil


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry
open GroundTheory.PAdicHodge
open CrystallineSemistableComparison
open CrystallineSemistableComparison.GlueB'
variable {l : ℕ} [Fact l.Prime]
variable {K : IntermediateField ℚ_[l] (PadicAlgCl l)}
variable (Amp : ∀ M : Model l K, E.LineData M.X → Prop)
namespace CrystallineSemistableComparison.GlueB'
theorem _root_.solution (hMain : B.Main l) (hC : B.Compat l) {M : Model l K} (a : (dat Amp).Ch M) (hM : M.Sm) (j : ℕ) :
    ∃ n : ℕ, ∀ y, ∃ x, (dat Amp).fil a j n x ∧ bβ Amp hC a j x = (per l K).t ^ n • y := by
  obtain ⟨d, ⟨A⟩⟩ := atlas_of hM
  obtain ⟨ε, u, -, ht⟩ := GlueBE.exists_eps_period_t_unit l K
  obtain ⟨N, hN⟩ := hMain d j
  refine ⟨2 * N, fun y => ?_⟩
  obtain ⟨x, hx, hxy⟩ := GlueBL.lim_surj_fil (βS hC (B.schFn M.p) (okToOC l K) false j) ε.μ u (per l K).t N ht
    (fun n r => B.HcFil (B.schFn M.p) (okToOC l K) false n r j)
    (fun n r x hx => hC.smul_fil (B.schFn M.p) (okToOC l K) false n r j ε.μ (ε.μ_mem false (PAlg.base l) n) x hx)
    (fun n x hx => ((hN (B.schFn M.p) (okToOC l K) ε A n).1 false).1 x hx)
    (fun n y => (hN (B.schFn M.p) (okToOC l K) ε A n).2 y) y
  exact ⟨x, hx, hxy⟩
end CrystallineSemistableComparison.GlueB'
