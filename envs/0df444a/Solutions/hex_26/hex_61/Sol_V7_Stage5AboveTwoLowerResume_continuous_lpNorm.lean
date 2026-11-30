-- Prove2me | solution 1 for V7.Stage5AboveTwoLowerResume.continuous_lpNorm
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:42:34.000697+00:00
-- url     : https://prove2.me/submissions/a42911e4-745c-42c4-8e96-4410cca940a2

import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Definitions.hex_c4.hex_d5.Def_V7_Proofs_Stage5AboveTwoLowerS5AFinalRepair_OriginFrechet
import Definitions.hex_44.hex_49.Def_V7_Proofs_Stage5AboveTwoLowerS5AGlobalC2_Calculus
import Definitions.hex_dd.hex_6d.Def_V7_Proofs_Stage5AboveTwoLowerResume_InfimalAttainment
import Theorems.hex_61.hex_42.Thm_O3_Stage2RouteC_lpNorm_eq_piLpNorm


set_option autoImplicit true
open scoped BigOperators
open V7 V7.Stage5AboveTwoLowerResume
open Stage5AboveTwoLower.S5ARepair
open Stage5AboveTwoLower.S5AFinalRepair
open Stage5AboveTwoLower
namespace V7.Stage5AboveTwoLowerResume
theorem _root_.solution {p : ℝ} (hp : 1 ≤ p) {d : ℕ} :
    Continuous (fun z : Point d ↦ lpNorm p z) := by
  let e : ENNReal := ENNReal.ofReal p
  let _ : Fact (1 ≤ e) := ⟨ENNReal.one_le_ofReal.mpr hp⟩
  have hto : Continuous
      (fun z : Point d ↦ (WithLp.toLp e z : PiLp e (fun _ : Fin d ↦ ℝ))) :=
    PiLp.continuous_toLp e (fun _ : Fin d ↦ ℝ)
  have hn := continuous_norm.comp hto
  apply hn.congr
  intro z
  exact (O3.Stage2RouteC.lpNorm_eq_piLpNorm hp z).symm
end V7.Stage5AboveTwoLowerResume
