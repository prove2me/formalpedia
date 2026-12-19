-- Prove2me | solution 1 for P08_ThreeBitCaps
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T22:04:21.287087+00:00
-- url     : https://prove2.me/submissions/9b4a312b-59bc-4774-bf95-9f6fbac4f928

import Definitions.hex_88.hex_43.Def_P08_ThreeBitCapsModel

open ThreeBitCaps

namespace ThreeBitCaps

theorem mem_caps (s : Finset V) : s ∈ caps ↔ Cap s := by
  rw [caps, Finset.mem_filter, Finset.mem_powerset]
  refine ⟨And.right, fun h => ⟨?_, h⟩⟩
  have cover : ∀ x : V, x ≠ 0 → x ∈ labels := by decide
  intro x hx
  exact cover x (fun e => h.1 (e ▸ hx))

theorem mem_size (n : Nat) (s : Finset V) : s ∈ ofSize n ↔ Cap s ∧ s.card = n := by
  rw [ofSize, Finset.mem_filter, mem_caps]

set_option maxRecDepth 8192
set_option maxHeartbeats 1500000

theorem bounded : ∀ s ∈ caps, s.card ≤ 4 := by decide

theorem classify : ofSize 4 = displayed := by decide

theorem census : [0,1,2,3,4].map (fun n => (ofSize n).card) = [1,7,21,28,7] := by decide

theorem xor_zero : ∀ s ∈ displayed, xorSum s = 0 := by decide

theorem dependency : Dependency := by unfold Dependency; decide

end ThreeBitCaps

theorem solution : ThreeBitCaps.Statement := by
  have listed (s : Finset V) : (Cap s ∧ s.card = 4) ↔ s ∈ displayed := by
    rw [← classify, mem_size]
  exact ⟨fun s h => bounded s ((mem_caps s).mpr h), listed, by decide, by decide,
    by decide, by decide, fun s h hc => xor_zero s ((listed s).mp ⟨h,hc⟩),
    mem_size, census, dependency⟩

#print axioms bounded
#print axioms classify
#print axioms census
#print axioms xor_zero
#print axioms dependency
#print axioms solution
