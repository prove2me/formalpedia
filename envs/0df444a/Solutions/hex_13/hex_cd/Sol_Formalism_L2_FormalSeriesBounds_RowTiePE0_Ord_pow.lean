-- Prove2me | solution 1 for Formalism.L2.FormalSeriesBounds.RowTiePE0.Ord.pow
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-2
-- created : 2026-11-28T08:39:42.223052+00:00
-- url     : https://prove2.me/submissions/583a2ea0-763b-4792-ac7f-c80b83936353

import Definitions.hex_03.hex_80.Def_Formalism_LocalToGlobal_CharacterGerms_RowTiePGerm
import Definitions.hex_79.hex_da.Def_Formalism_LocalToGlobal_CharacterGerms_CoeffSubstEqSum
import Theorems.hex_db.hex_a2.Thm_Formalism_BaseCaseIdentities_OrdGE_mul
import Theorems.hex_06.hex_48.Thm_Formalism_BaseCaseIdentities_OrdGE_zero
import Theorems.hex_5f.hex_1e.Thm_Formalism_G_LogCR_Agree_mul
import Theorems.hex_d3.hex_c3.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_mul
import Theorems.hex_45.hex_6b.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_one
import Theorems.hex_56.hex_e5.Thm_Formalism_L2_FormalSeriesBounds_VF_Ge_zero


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPowerSeries ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ
open Formalism Formalism.L2 Formalism.L2.FormalSeriesBounds
open Formalism.L2.FormalSeriesBounds.RowTiePE0
variable {C : Type} [Field C] {V : VF C} {σ : Type}
namespace Formalism.L2.FormalSeriesBounds.RowTiePE0
namespace Ord
theorem _root_.solution {k : ℕ} {f : MvPowerSeries σ C} (hf : Ord k f) (e : ℕ) : Ord (k * e) (f ^ e) := by
  induction e with
  | zero => simpa only [mul_zero, pow_zero] using (Ord.one : Ord 0 (1 : MvPowerSeries σ C))
  | succ e ih =>
    rw [pow_succ, mul_add, mul_one]
    exact ih.mul hf
end Ord
end Formalism.L2.FormalSeriesBounds.RowTiePE0
