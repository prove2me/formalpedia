-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.insertLoadCode_correct
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:28:54.614976+00:00
-- url     : https://prove2.me/submissions/baed51fc-897b-4c6e-b38c-4e77373fd155

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option maxHeartbeats 2000000 in
theorem _root_.solution (b : SampledBases) (s : ArithmeticState)
    (idx eid u v : ℕ) (hpc : s.pc = 0) (hh : s.halted = false)
    (h0 : s.nr 0 = 0) (h20 : s.nr 20 = idx)
    (h107 : s.nr 107 = b.edgeIdBase) (h108 : s.nr 108 = b.edgeUBase) (h109 : s.nr 109 = b.edgeVBase)
    (heid : s.nm (b.edgeIdBase + idx) = eid)
    (hu : s.nm (b.edgeUBase + idx) = u)
    (hv : s.nm (b.edgeVBase + idx) = v) :
    ∃ s1, (arithmeticStep insertLoadCode)^[11] s = s1 ∧
      s1.pc = 11 ∧ s1.halted = false ∧ s1.nm = s.nm ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 20 = idx ∧ s1.nr 21 = s.nm 0 ∧ s1.nr 22 = u ∧ s1.nr 23 = v ∧
      s1.nr 24 = 1 ∧ s1.nr 27 = eid := by
  refine ⟨_, rfl, ?_⟩
  have hrun : (arithmeticStep insertLoadCode)^[11] s =
      {s with
        pc := 11
        nr := Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update s.nr 24 1) 21 (s.nm 0)) 26 b.edgeIdBase) 26 (b.edgeIdBase + idx))
          27 eid) 26 b.edgeUBase) 26 (b.edgeUBase + idx)) 22 u) 26 b.edgeVBase)
          26 (b.edgeVBase + idx)) 23 v} := by
    simp [Function.iterate_succ_apply', arithmeticStep, insertLoadCode, hpc, hh, h0, h20,
      h107, h108, h109, heid, hu, hv]
  rw [hrun]
  refine ⟨rfl, hh, rfl, rfl, rfl, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [Function.update_apply, (show r ≠ 21 by omega), (show r ≠ 22 by omega),
      (show r ≠ 23 by omega), (show r ≠ 24 by omega), (show r ≠ 26 by omega), (show r ≠ 27 by omega)]
  · simp [Function.update_apply, (show r ≠ 21 by omega), (show r ≠ 22 by omega),
      (show r ≠ 23 by omega), (show r ≠ 24 by omega), (show r ≠ 26 by omega), (show r ≠ 27 by omega)]
  · simp [Function.update_apply, h20]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]

end AdaptiveRefresh.Main.RAMImplementation


