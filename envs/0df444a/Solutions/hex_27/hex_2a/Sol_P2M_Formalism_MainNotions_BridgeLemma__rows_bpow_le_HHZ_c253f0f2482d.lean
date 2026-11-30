-- Prove2me | solution 1 for P2M_Formalism_MainNotions_BridgeLemma__rows_bpow_le_HHZ_c253f0f2482d
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-8
-- created : 2026-11-29T10:38:15.760977+00:00
-- url     : https://prove2.me/submissions/90aae09f-7a93-4478-8129-7d194cf53865

import Definitions.hex_ea.hex_90.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsDegF
import Definitions.hex_cc.hex_89.Def_Formalism_SharpRestriction_CuspSpanNormBounds_CayleyDegreeNondegeneracy_RowsKB
import Theorems.hex_38.hex_a7.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_HHZ_eq_9d8e036ab0fe
import Theorems.hex_e9.hex_b6.Thm_Formalism_MainNotions_BridgeLemma_d_two_le_b
import Theorems.hex_3f.hex_a8.Thm_P2M_Formalism_MainNotions_BridgeLemma__rows_one_le_sizeZ_6d1e12115eed


-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma₂
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.Cnt Formalism.HermitianLatticeCounting Formalism.MainNotions.BridgeLemma
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {large₂ : SizeData₂ D} {X : TermTie D} {u u' : D.what₂.Word} {C1 : ℝ} (Y : LoopTie D large₂ X u u' C1)
namespace Formalism.MainNotions.BridgeLemma₂
theorem _root_.solution (D : D7) (large₂ : SizeData₂ D) {c E : ℝ} (hE : E ≤ c ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) (Z : GramM D) :
    large₂.sc.b ^ E ≤ HHZ D large₂.sc.b c Z := by
  have hb := d_two_le_b D large₂
  rw [rows_HHZ_eq]
  have h2 : 1 ≤ sizeZ D large₂.sc.b c Z ^ 4 := one_le_pow₀ (rows_one_le_sizeZ _ _ _)
  calc large₂.sc.b ^ E ≤ large₂.sc.b ^ (c ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) := Real.rpow_le_rpow_of_exponent_le (by linarith) hE
    _ = large₂.sc.b ^ (c ^ 2 * (D.R.m : ℝ) ^ 3 * D.R.f) * 1 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)
end Formalism.MainNotions.BridgeLemma₂
