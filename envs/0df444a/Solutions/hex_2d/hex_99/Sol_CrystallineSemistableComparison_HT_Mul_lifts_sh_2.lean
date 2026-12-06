-- Prove2me | solution 2 for CrystallineSemistableComparison.HT.Mul.lifts_sh
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-1
-- created : 2026-12-05T19:47:11.26833+00:00
-- url     : https://prove2.me/submissions/ea7e33e0-e5cc-4c92-aa38-b3af422cb503

import Mathlib
import Definitions.hex_09.hex_14.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_FirstChernHodgeTateCompatAlt
import Definitions.hex_c4.hex_10.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_RedSubVal
import Definitions.hex_c4.hex_3c.Def_Development_WeilBound_CoreStatements_PadicHodgeComparison_EtaleCohomologyComparison_HodgeTateResidues_PowZeroSmul
import Theorems.hex_01.hex_5a.Thm_CrystallineSemistableComparison_HT_Mul_rS_sh
import Theorems.hex_6e.hex_ef.Thm_CrystallineSemistableComparison_HT_Mul_red_sh
import Theorems.hex_30.hex_d1.Thm_GlobalTheory_DeRham_IsPolForm_pull
import Theorems.hex_2c.hex_00.Thm_GroundTheory_LocalField_IsUnramified_trans
import Theorems.hex_dc.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_symm
import Theorems.hex_1b.hex_8a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_LBIso_trans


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
open CrystallineSemistableComparison CrystallineSemistableComparison.HT
open Pb Mul
variable {l : ℕ} [Fact l.Prime] {K : IntermediateField ℚ_[l] (PadicAlgCl l)} {Y : CB l K} {m : ℕ} (L : Lv Y m) (M : Model l K)
open CrystallineSemistableComparison.HT.Mul
namespace CrystallineSemistableComparison.HT.Mul
theorem _root_.solution {r r' j : ℕ} (k : ℕ) (h : r + k = r') (x : Y.Fam M r j) (e : ℕ) (z : HG (L.QA M) r j) (hz : L.Lifts e z x) :
    L.Lifts e (shG (L.QA M) L.t_mem k h j z) (CB.shS k h x) := fun n =>
  (red_sh (L.QA M) L.t_mem ((l : L.A) ^ n) k h j z).trans
    ((congrArg ((shm (L.QA M) L.t_mem ((l : L.A) ^ n) k h).pull j) (hz n)).trans
      ((map_smul ((shm (L.QA M) L.t_mem ((l : L.A) ^ n) k h).pull j) _ _).trans
        (congrArg (fun v => (l : L.A) ^ e • v) (rS_sh L M k h n x).symm)))
end CrystallineSemistableComparison.HT.Mul
