-- Prove2me | solution 1 for O3.Stage3Anchor.anchorNormingVector_lpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:41:54.849102+00:00
-- url     : https://prove2.me/submissions/59a78def-58dd-4815-9dbe-2c49f7af8d68

import Definitions.hex_15.hex_ca.Def_O3_Anchor
import Definitions.hex_5e.hex_3f.Def_O3_Stage2RouteB
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_49.hex_c2.Def_O3_Stage2RouteD
import Definitions.hex_04.hex_3f.Def_O3_Stage3AnchorNorming
import Theorems.hex_bf.hex_6d.Thm_O3_Stage3Anchor_conjugateExponent_conjugateExponent
import Theorems.hex_f5.hex_91.Thm_O3_Stage3Anchor_anchorNormingVector_eq_inv_smul_dualityMap
import Theorems.hex_e4.hex_49.Thm_O3_Stage2RouteB_lpNorm_dualityMap
import Theorems.hex_0f.hex_25.Thm_O3_Stage2RouteC_lpNorm_smul
import Theorems.hex_27.hex_ba.Thm_O3_lpNorm_pos_of_ne_zero
import Theorems.hex_4f.hex_c1.Thm_O3_one_lt_conjugateExponent


set_option autoImplicit true
open O3
open O3.Stage3Anchor
namespace O3.Stage3Anchor
theorem _root_.solution {p : ℝ} (hp : 1 < p) {d : ℕ}
    (g : Vec d) (hg : g ≠ 0) :
    lpNorm p (anchorNormingVector (conjugateExponent p) g) = 1 := by
  let q := conjugateExponent p
  have hq : 1 < q := one_lt_conjugateExponent hp
  have hn : 0 < lpNorm q g := lpNorm_pos_of_ne_zero hg
  rw [anchorNormingVector_eq_inv_smul_dualityMap hq g hg]
  rw [Stage2RouteC.lpNorm_smul (by linarith : 1 ≤ p)]
  have hJ := Stage2RouteB.lpNorm_dualityMap hq g
  rw [conjugateExponent_conjugateExponent hp] at hJ
  rw [hJ, abs_of_pos (inv_pos.mpr hn)]
  exact inv_mul_cancel₀ hn.ne'
end O3.Stage3Anchor
