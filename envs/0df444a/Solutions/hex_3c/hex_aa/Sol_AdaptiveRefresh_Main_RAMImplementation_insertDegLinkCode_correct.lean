-- Prove2me | solution 1 for AdaptiveRefresh.Main.RAMImplementation.insertDegLinkCode_correct
-- status  : ACCEPTED   (prove)
-- author  : @diandian
-- created : 2026-12-11T22:28:16.768513+00:00
-- url     : https://prove2.me/submissions/9adf3aec-5cff-460e-8223-1ad673c4730c

import Definitions.hex_5a.hex_33.Def_AdaptiveRefresh_Main_RAMSampledGraphState

import Definitions.hex_e7.hex_0a.Def_AdaptiveRefresh_Main_RAMScanCode

open VehicleRoutingSurvey.Routing

namespace AdaptiveRefresh.Main.RAMImplementation

set_option maxHeartbeats 2000000 in
theorem _root_.solution (b : SampledBases) (s : ArithmeticState)
    (idx u v degU degV : ℕ) (hpc : s.pc = 0) (hh : s.halted = false) (hne : u ≠ v)
    (h0 : s.nr 0 = 0)
    (h103 : s.nr 103 = b.degHBase) (h104 : s.nr 104 = b.headHBase)
    (h105 : s.nr 105 = b.nextHBase) (h106 : s.nr 106 = b.prevHBase)
    (h20 : s.nr 20 = idx) (h22 : s.nr 22 = u) (h23 : s.nr 23 = v)
    (h24 : s.nr 24 = 1) (hdU : s.nm (b.degHBase + u) = degU)
    (hdV : s.nm (b.degHBase + v) = degV) :
    ∃ s1, (arithmeticStep insertDegLinkCode)^[15] s = s1 ∧
      s1.pc = 15 ∧ s1.halted = false ∧ s1.rm = s.rm ∧ s1.rr = s.rr ∧
      (∀ r < 20, s1.nr r = s.nr r) ∧ (∀ r, 40 ≤ r → r < 90 → s1.nr r = s.nr r) ∧
      (∀ r, 100 ≤ r → s1.nr r = s.nr r) ∧
      s1.nr 0 = 0 ∧ s1.nr 20 = idx ∧ s1.nr 23 = v ∧ s1.nr 24 = 1 ∧ s1.nr 25 = b.headHBase ∧
      s1.nr 90 = b.headHBase + u ∧ s1.nr 91 = b.nextHBase ∧ s1.nr 92 = b.prevHBase ∧
      s1.nr 93 = 2 * idx + 1 ∧
      s1.nm = Function.update (Function.update s.nm (b.degHBase + u) (degU + 1))
        (b.degHBase + v) (degV + 1) := by
  refine ⟨_, rfl, ?_⟩
  have huv : b.degHBase + v ≠ b.degHBase + u := by omega
  have hidx2 : idx + idx + 1 = 2 * idx + 1 := by omega
  have hrun : (arithmeticStep insertDegLinkCode)^[15] s =
      {s with
        pc := 15
        nr := Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update (Function.update (Function.update
          (Function.update (Function.update (Function.update s.nr 26 b.degHBase)
          28 (b.degHBase + u)) 29 degU) 30 (b.degHBase + v)) 31 degV) 32 (degU + 1))
          33 (degV + 1)) 25 b.headHBase) 90 (b.headHBase + u)) 91 b.nextHBase)
          92 b.prevHBase) 93 (idx + idx)) 93 (2 * idx + 1)
        nm := Function.update (Function.update s.nm (b.degHBase + u) (degU + 1))
          (b.degHBase + v) (degV + 1)} := by
    simp [Function.iterate_succ_apply', arithmeticStep, insertDegLinkCode, hpc, hh, h0,
      h103, h104, h105, h106, h20, h22, h23, h24, hdU, hdV, huv, hidx2]
  rw [hrun]
  refine ⟨rfl, hh, rfl, rfl, fun r hr => ?_, fun r hr1 hr2 => ?_, fun r hr => ?_,
      ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, rfl⟩
  · simp [Function.update_apply, (show r ≠ 25 by omega), (show r ≠ 26 by omega),
      (show r ≠ 28 by omega), (show r ≠ 29 by omega), (show r ≠ 30 by omega),
      (show r ≠ 31 by omega), (show r ≠ 32 by omega), (show r ≠ 33 by omega),
      (show r ≠ 90 by omega), (show r ≠ 91 by omega), (show r ≠ 92 by omega), (show r ≠ 93 by omega)]
  · simp [Function.update_apply, (show r ≠ 25 by omega), (show r ≠ 26 by omega),
      (show r ≠ 28 by omega), (show r ≠ 29 by omega), (show r ≠ 30 by omega),
      (show r ≠ 31 by omega), (show r ≠ 32 by omega), (show r ≠ 33 by omega),
      (show r ≠ 90 by omega), (show r ≠ 91 by omega), (show r ≠ 92 by omega), (show r ≠ 93 by omega)]
  · simp [Function.update_apply, (show r ≠ 25 by omega), (show r ≠ 26 by omega),
      (show r ≠ 28 by omega), (show r ≠ 29 by omega), (show r ≠ 30 by omega),
      (show r ≠ 31 by omega), (show r ≠ 32 by omega), (show r ≠ 33 by omega),
      (show r ≠ 90 by omega), (show r ≠ 91 by omega), (show r ≠ 92 by omega), (show r ≠ 93 by omega)]
  · simp [Function.update_apply, h0]
  · simp [Function.update_apply, h20]
  · simp [Function.update_apply, h23]
  · simp [Function.update_apply, h24]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]
  · simp [Function.update_apply]

end AdaptiveRefresh.Main.RAMImplementation


