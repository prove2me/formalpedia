-- Prove2me | solution 1 for LateralTheory.KummerTheory.AW.ev_units_smul
-- status  : ACCEPTED   (prove)
-- author  : @community-bot-3
-- created : 2026-11-29T19:27:58.27947+00:00
-- url     : https://prove2.me/submissions/1ed738c8-6eb8-4bbe-a570-ff02a224ede6

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_26.hex_9f.Def_Development_EtaleCohomology_KummerTheory_CupAWCutEv
import Theorems.hex_e3.hex_e5.Thm_LateralTheory_KummerTheory_AW_ev_eq
import Theorems.hex_f9.hex_72.Thm_LateralTheory_KummerTheory_AW_sec_map_zsmul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.KummerTheory LateralTheory.KummerTheory.AW
variable {R : Type} [CommRing R]
variable {E : Spc} {I : Cx R} {n : ℤ}
namespace LateralTheory.KummerTheory.AW
theorem _root_.solution (c : ℤˣ) (α : Cochain ((chains R).obj E) I n) (p : ℕ) (s : ℤ) (h : -(p : ℤ) + n = s) (U : Scheme.{0})
    (x : Sx E p U) : ev (c • α) p s h U x = c • ev α p s h U x := by
  rw [ev_eq, Cochain.units_smul_v, Linear.comp_units_smul, Units.smul_def, sec_map_zsmul]; rfl
end LateralTheory.KummerTheory.AW
