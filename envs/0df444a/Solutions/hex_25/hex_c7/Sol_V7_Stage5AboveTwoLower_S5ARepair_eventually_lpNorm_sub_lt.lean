-- Prove2me | solution 1 for V7.Stage5AboveTwoLower.S5ARepair.eventually_lpNorm_sub_lt
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T16:38:25.952229+00:00
-- url     : https://prove2.me/submissions/ebfd7794-b22b-486b-984c-66feced25e1d

import Definitions.hex_11.hex_12.Def_V7_Proofs_Stage5AboveTwoLower_LocalityBridge
import Definitions.hex_8f.hex_cd.Def_O3_Stage2RouteC
import Definitions.hex_aa.hex_87.Def_V7_Proofs_Stage5AboveTwoLowerS5ARepair_InfimalLocality
import Theorems.hex_61.hex_42.Thm_O3_Stage2RouteC_lpNorm_eq_piLpNorm
import Theorems.hex_6c.hex_88.Thm_O3_lpNorm_zero
attribute [local simp] O3.lpNorm_zero


section
set_option autoImplicit true
namespace V7.Stage5AboveTwoLower.S5ARepair
private lemma continuous_lpNorm {p : ℝ} (hp : 1 ≤ p) :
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
end V7.Stage5AboveTwoLower.S5ARepair
end

set_option autoImplicit true
open V7 V7.Stage5AboveTwoLower V7.Stage5AboveTwoLower.S5ARepair
namespace V7.Stage5AboveTwoLower.S5ARepair
theorem _root_.solution {p eta : ℝ} (hp : 1 ≤ p)
    (heta : 0 < eta) (x : Point d) :
    ∀ᶠ y in nhds x, lpNorm p (y - x) < eta := by
  have hc : ContinuousAt (fun y : Point d ↦ lpNorm p (y - x)) x :=
    (continuous_lpNorm hp).continuousAt.comp'
      (continuousAt_id.sub continuousAt_const)
  have hzero : lpNorm p (x - x) = 0 := by
    rw [sub_self]
    change O3.lpNorm p (0 : Point d) = 0
    exact O3.lpNorm_zero (by linarith : 0 < p)
  have hmem : Set.Iio eta ∈ nhds (lpNorm p (x - x)) := by
    rw [hzero]
    exact Iio_mem_nhds heta
  exact hc hmem
end V7.Stage5AboveTwoLower.S5ARepair
