-- Prove2me | solution 1 for Kyprianou.Ch08.StageB.strict_lower_clock_restart_after_safe_prefix
-- status  : ACCEPTED   (prove)
-- author  : @WillR
-- created : 2026-12-05T13:45:47.432779+00:00
-- url     : https://prove2.me/submissions/82723362-b030-4843-812f-ea8565ead101

import Definitions.hex_83.hex_9c.Def_Kyprianou_Ch08_StageCFoundation_A
import Theorems.hex_20.hex_af.Thm_Kyprianou_Ch08_StageB_strict_upper_clock_translates_after_safe_prefix
import Mathlib.Topology.Instances.ENNReal.Lemmas

set_option autoImplicit false
open Set Kyprianou.Ch08 Kyprianou.Ch08.StageB
open scoped NNReal ENNReal

theorem solution (X Y : ℝ≥0 → ℝ) (T : ℝ≥0)
    (hpre : ∀ s ≤ T, 0 ≤ X s) (hpost : ∀ s, X (T+s) = Y s) :
    @Eq ℝ≥0∞ (tauMinus (fun s (_ : Unit) => X s) 0 ())
      ((T : ℝ≥0∞) + (show ℝ≥0∞ from tauMinus (fun s (_ : Unit) => Y s) 0 ())) := by
  let W := fun s (_ : Unit) => -X s
  have h := strict_upper_clock_translates_after_safe_prefix W () T 0
    (fun s hs => neg_nonpos.mpr (hpre s hs))
  have h1 : @Eq ℝ≥0∞ (tauPlus W 0 ()) (tauMinus (fun s (_ : Unit) => X s) 0 ()) := by
    unfold tauPlus tauMinus
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq,W,neg_pos]
  have h2 : @Eq ℝ≥0∞ (tauPlus (fun s (_ : Unit) => W (T+s) ()) 0 ())
      (tauMinus (fun s (_ : Unit) => Y s) 0 ()) := by
    unfold tauPlus tauMinus
    congr 1
    ext s
    simp only [Set.mem_ofPred_eq,W,hpost,neg_pos]
  rwa [h1,h2] at h
