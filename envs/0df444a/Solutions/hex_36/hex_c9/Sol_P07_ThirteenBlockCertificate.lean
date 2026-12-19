-- Prove2me | solution 1 for P07_ThirteenBlockCertificate
-- status  : ACCEPTED   (prove)
-- author  : @hao jia
-- created : 2026-12-18T21:27:48.933972+00:00
-- url     : https://prove2.me/submissions/9ba3eaaf-e67f-4575-b99f-14c909536123

import Definitions.hex_9a.hex_76.Def_P07_ThirteenBlockCertificateModel

namespace P13.P07Partition13Witness

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem certificate_has_13_blocks : witnessOK = true := by decide

theorem uniqueIndex {L : List (List Nat)} (h : L.flatten.Nodup) {x : Nat}
    (hx : x ∈ L.flatten) : ∃! i : Fin L.length, x ∈ L.get i := by
  obtain ⟨s,hs,hx⟩ := List.mem_flatten.mp hx
  obtain ⟨i,rfl⟩ := List.mem_iff_get.mp hs
  have cross := (List.pairwise_flatten.mp h).2
  refine ⟨i,hx,?_⟩
  intro j hj
  rcases Nat.lt_trichotomy j.val i.val with lt|eq|gt
  · exact (cross.rel_get_of_lt (show j < i from lt) x hj x hx rfl).elim
  · exact Fin.ext eq
  · exact (cross.rel_get_of_lt (show i < j from gt) x hx x hj rfl).elim

theorem exactPartition : Statement := by
  have ok := certificate_has_13_blocks
  simp only [witnessOK, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    Bool.not_eq_true', List.isEmpty_eq_false_iff, xorClosed, List.contains_iff_mem] at ok
  obtain ⟨⟨⟨⟨size, fiberSize⟩, flatSize⟩, once⟩, valid⟩ := ok
  have nd : zeroFiber.Nodup := List.Nodup.filter _ List.nodup_range
  have sub : zeroFiber ⊆ blocks.flatten := by
    intro x hx
    exact List.count_pos_iff.mp (by rw [once x hx]; decide)
  have perm : zeroFiber.Perm blocks.flatten :=
    (nd.subperm sub).perm_of_length_le (Nat.le_of_eq (flatSize.trans fiberSize.symm))
  have flatNd := nd.perm perm
  exact ⟨size, fiberSize, flatSize, valid, perm.symm, flatNd,
    fun _ => perm.symm.mem_iff, once, fun _ hx => uniqueIndex flatNd (sub hx)⟩

end P13.P07Partition13Witness

theorem solution : P13.P07Partition13Witness.Statement :=
  P13.P07Partition13Witness.exactPartition
