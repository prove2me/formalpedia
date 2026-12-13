-- Prove2me | Definitions.hex_21.hex_8c.Def_DSubmissionAdaptiveNativeBundleFiberSemantics
-- name    : DSubmissionAdaptiveNativeBundleFiberSemantics
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T21:38:19.254633+00:00
-- url     : https://prove2.me/theorems/218c9692-0002-54c3-9bf0-d72b4b7cd3b2
-- title:
--   D module Submission.AdaptiveNative.BundleFiberSemantics
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_35.hex_c0.Def_DSubmissionAdaptiveNativeBundleBitOrder
import Definitions.hex_4f.hex_e6.Def_DSubmissionAdaptiveNativeRectangleCallbackLedgerRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Walsh semantics of the actual gathered child fibers

Every physical address has a base and a fiber address in the numeric
offset tapes. The scatter reads that one child's output exactly once.
Consequently the kernel is the Walsh character on selected positions
times equality of the unselected positions.
-/

namespace AdaptiveDFT.BundleFiberSemantics
open OAI.PowerSaving OAI.PowerSaving.RAM OAI.PowerSaving.Binary Finset Matrix
open AdaptiveAxisPassRAM (ChildPort Input bitOffsets OffsetLayout gathered children written)
open RectangleCallbackLedgerRAM (AtWidth decode actual_child)
open BundleBitOrder (count word offsets)
noncomputable section

theorem scatter_at (h : Handler ChildPort) (u : Input.T) (hl : OffsetLayout u.1 u.2.len)
    (b j : ℕ) (hb : b<u.1.1.len) (hj : j<u.1.2.len) :
    (Tape.sow u.2.len u.2.len 0 (written h u)).look (u.1.1.look b 0+u.1.2.look j 0) 0 =
      (children h u b).val.look j 0 := by
  let n := u.1.2.len
  let i := b*n+j
  have hi : i<u.2.len := by
    rw [←hl.volume_eq]
    exact DigitArith.lt_join hb hj
  have hd : i/n=b := by
    dsimp only [i]
    rw [Nat.mul_comm b n,Nat.mul_add_div hl.fiberPositive,Nat.div_eq_of_lt hj,add_zero]
  have hm : i%n=j := by
    dsimp only [i]
    rw [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hj]
  have hw : written h u i = (u.1.1.look b 0+u.1.2.look j 0,(children h u b).val.look j 0) := by
    unfold written
    change (u.1.1.look (i/n) 0+u.1.2.look (i%n) 0,(children h u (i/n)).val.look (i%n) 0)=_
    rw [hd,hm]
  have hh := Tape.sow_look_written (f := written h u) (out := (0:ℂ)) (z := (0:ℂ))
    (hl.inside b hb j hj) hi (congrArg Prod.fst hw)
  rw [hw] at hh
  apply hh
  intro s his hs he
  have hd' : s/n<u.1.1.len := (Nat.div_lt_iff_lt_mul hl.fiberPositive).2 (by rwa [hl.volume_eq])
  have hm' : s%n<u.1.2.len := Nat.mod_lt _ hl.fiberPositive
  have hparts := hl.unique _ hd' _ hm' b hb j hj he
  have hs' : s=i := by
    rw [←Nat.div_add_mod' s n,hparts.1,hparts.2]
  exact (Nat.ne_of_gt his) hs'

/-- An actual child sees the input at fixed spectator bits in the canonical
low-first order, and scatter puts its output at those same spectators. -/
theorem fiber_look (h : Handler ChildPort) (pick : ℕ → Bool) (k : ℕ) (X : Tape ℂ)
    (hX : X.len=2^k) (price cap : ℕ)
    (hc : AtWidth h (count pick true k) price cap) (y : Bits k) :
    let F := word pick k
    (Tape.sow X.len X.len 0 (written h (bitOffsets pick k,X))).look ((bits k).loc y) 0 =
      ∑ x : Bits (count pick true k), sign (dot (F y).2 x)*
        X.look ((bits k).loc (F.symm ((F y).1,x))) 0 := by
  let F := word pick k
  let u : Input.T := (bitOffsets pick k,X)
  let c := count pick false k
  let d := count pick true k
  let b := (bits c).loc (F y).1
  let j := (bits d).loc (F y).2
  have hb : b<u.1.1.len := by
    rw [show u.1.1.len=2^c from BundleBitOrder.offsets_len pick false k]
    exact (bits c).bd _
  have hj : j<u.1.2.len := by
    rw [show u.1.2.len=2^d from BundleBitOrder.offsets_len pick true k]
    exact (bits d).bd _
  have ho : (bits k).loc y=u.1.1.look b 0+u.1.2.look j 0 := BundleBitOrder.packed pick k y
  have hl : OffsetLayout u.1 u.2.len := hX.symm ▸ AdaptiveAxisPassRAM.bitOffsets_layout pick k
  change (Tape.sow X.len X.len 0 (written h u)).look ((bits k).loc y) 0 = _
  rw [ho,scatter_at h u hl b j hb hj]
  have hx : (gathered u b).len=2^d := BundleBitOrder.offsets_len pick true k
  have hp := (actual_child hc (gathered u b) hx).result
  unfold children at *
  rw [hp,AdaptiveRootFreeDriver.output,Layout.read]
  unfold Matrix.mulVec dotProduct
  apply sum_congr rfl
  intro x _
  change wal (Fin (count pick true k)) (F y).2 x * _ = _
  rw [wal_apply]
  apply congrArg (sign (dot (F y).2 x)*·)
  unfold decode gathered
  have hxb : (bits d).loc x<u.1.2.len := by
    change (bits d).loc x<(gathered u b).len
    rw [hx]; exact (bits d).bd _
  rw [Tape.look_tab,if_pos hxb]
  congr 1
  have ht := BundleBitOrder.packed pick k (F.symm ((F y).1,x))
  change _ = (offsets pick false k).look ((bits c).loc (F (F.symm ((F y).1,x))).1) 0 +
    (offsets pick true k).look ((bits d).loc (F (F.symm ((F y).1,x))).2) 0 at ht
  rw [Equiv.apply_symm_apply] at ht
  exact ht.symm

def entry (pick : ℕ → Bool) {k : ℕ} (y x : Bits k) : ℂ :=
  if ∀ i : Fin k, pick i.val=false → x i=y i then
    sign (∑ i : Fin k, if pick i.val then y i*x i else 0) else 0

theorem fiber_kernel (h : Handler ChildPort) (pick : ℕ → Bool) (k : ℕ) (X : Tape ℂ)
    (hX : X.len=2^k) (price cap : ℕ)
    (hc : AtWidth h (count pick true k) price cap) (y : Bits k) :
    (Tape.sow X.len X.len 0 (written h (bitOffsets pick k,X))).look ((bits k).loc y) 0 =
      ∑ x : Bits k, (if ∀ i : Fin k, pick i.val=false → x i=y i then
        sign (∑ i : Fin k, if pick i.val then y i*x i else 0) else 0)*X.look ((bits k).loc x) 0 := by
  classical
  let F := word pick k
  rw [fiber_look h pick k X hX price cap hc y,←F.symm.sum_comp,Fintype.sum_prod_type]
  have hterm (b : Bits (count pick false k)) (x : Bits (count pick true k)) :
      (if ∀ i : Fin k, pick i.val=false → F.symm (b,x) i=y i then
        sign (∑ i : Fin k, if pick i.val then y i*F.symm (b,x) i else 0) else 0)*
          X.look ((bits k).loc (F.symm (b,x))) 0 =
      if b=(F y).1 then sign (dot (F y).2 x)*X.look ((bits k).loc (F.symm ((F y).1,x))) 0 else 0 := by
    have hb : (∀ i : Fin k, pick i.val=false → F.symm (b,x) i=y i) ↔ b=(F y).1 := by
      rw [←BundleBitOrder.base_eq pick k]
      change (F (F.symm (b,x))).1=(F y).1 ↔ b=(F y).1
      rw [Equiv.apply_symm_apply]
    have hd := BundleBitOrder.fiber_dot pick k y (F.symm (b,x))
    change dot (F y).2 (F (F.symm (b,x))).2 = _ at hd
    rw [Equiv.apply_symm_apply] at hd
    by_cases he : b=(F y).1
    · rw [if_pos (hb.mpr he),if_pos he,←hd,he]
    · rw [if_neg (he ∘ hb.mp),if_neg he,zero_mul]
  simp_rw [hterm]
  rw [sum_comm]
  simp
  rfl

/-- The theorem applies directly to the RAM image of a nonempty charged
or free bundle. Its one recursive contract uses the emitted width. -/
theorem routed_kernel (h : Handler ChildPort) (flags : Tape ℕ) (f : ℕ) (X : Tape ℂ)
    (hF : 0<flags.len) (hX : X.len=2^(f*flags.len)) (price cap : ℕ)
    (hu : 0<f*(LinearBundleRAM.axes flags).card)
    (hc : AtWidth h (f*(LinearBundleRAM.axes flags).card) price cap) (y : Bits (f*flags.len)) :
    let pick := LinearBundleRAM.selected flags
    (ChargedRectangleBundlesRAM.routed h flags f X).look ((bits (f*flags.len)).loc y) 0 =
      ∑ x : Bits (f*flags.len), entry pick y x * X.look ((bits (f*flags.len)).loc x) 0 := by
  intro pick
  have hcount : count pick true (f*flags.len)=f*(LinearBundleRAM.axes flags).card :=
    Nat.pow_right_injective (by decide : 2≤2) ((BundleBitOrder.offsets_len pick true _).symm.trans
      (LinearBundleRAM.dimensions flags f hF).1)
  rw [ChargedRectangleBundlesRAM.routed,if_neg hu.ne']
  exact fiber_kernel h pick (f*flags.len) X hX price cap (hcount.symm ▸ hc) y

end
end AdaptiveDFT.BundleFiberSemantics


