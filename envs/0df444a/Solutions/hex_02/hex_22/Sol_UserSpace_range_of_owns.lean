-- Prove2me | solution 1 for UserSpace.range_of_owns
-- status  : ACCEPTED   (prove)
-- author  : @dbenbenn
-- created : 2026-11-29T10:23:08.882626+00:00
-- url     : https://prove2.me/submissions/19c0c5e2-0c94-4cf1-9d17-a0557804cd61

import Definitions.hex_41.hex_0f.Def_UserSpace_Addr

open Arm64

namespace UserSpace.RangeProof

theorem range_of_owns_dev {h : Heap} {base : BitVec 64} {len : Nat} (hu : HeapOk h) (hlen : 0 < len)
    (hown : ∀ i < len, (h.phys (base + BitVec.ofNat 64 i)).isSome = true) : Range base len := by
  unfold Range
  have h0 : Addr base := by
    have := hu (base + BitVec.ofNat 64 0) (Or.inl (hown 0 hlen))
    simpa [Addr] using this
  unfold Addr at h0
  apply Classical.byContradiction
  intro hc
  have hi : 2 ^ 48 - base.toNat < len := by omega
  have := hu _ (Or.inl (hown _ hi))
  unfold Addr at this
  rw [BitVec.toNat_add, BitVec.toNat_ofNat] at this
  have hb : base.toNat < 2 ^ 64 := base.isLt
  rw [Nat.mod_eq_of_lt (by omega : 2 ^ 48 - base.toNat < 2 ^ 64),
    Nat.mod_eq_of_lt (by omega : base.toNat + (2 ^ 48 - base.toNat) < 2 ^ 64)] at this
  omega

end UserSpace.RangeProof

open Arm64 UserSpace in
theorem solution {h : Heap} {base : BitVec 64} {len : Nat} (hu : HeapOk h) (hlen : 0 < len)
    (hown : ∀ i < len, (h.phys (base + BitVec.ofNat 64 i)).isSome = true) : Range base len :=
  UserSpace.RangeProof.range_of_owns_dev hu hlen hown
