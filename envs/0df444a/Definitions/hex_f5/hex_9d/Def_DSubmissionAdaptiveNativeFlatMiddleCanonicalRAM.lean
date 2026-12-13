-- Prove2me | Definitions.hex_f5.hex_9d.Def_DSubmissionAdaptiveNativeFlatMiddleCanonicalRAM
-- name    : DSubmissionAdaptiveNativeFlatMiddleCanonicalRAM
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:13:02.918073+00:00
-- url     : https://prove2.me/theorems/f59d283b-4863-5997-b437-4e03bc796011
-- title:
--   D module Submission.AdaptiveNative.FlatMiddleCanonicalRAM
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_11.hex_50.Def_DSubmissionAdaptiveNativeFlatMiddleSchedulerRAM
import Definitions.hex_9f.hex_24.Def_DSubmissionRippleRoleMoves

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # The scheduled Walsh transform on the verifier's canonical bit tapes

The kernel character proof numbers coordinates from the high bit. The verifier
layout numbers them from the low bit. The same reversal of the input and output
indices preserves the dot product, so the actual RAM needs no permutation.
-/

namespace AdaptiveDFT.FlatMiddleCanonicalRAM
open OAI.PowerSaving OAI.PowerSaving.RAM Finset Matrix
open FlatLabelConvolutionRAM (pack)
open AdaptiveSignedRoutingRAM.Butterfly (iterLayers)
noncomputable section

def reverseBits (k : ℕ) : Equiv.Perm (Binary.Bits k) where
  toFun x i := x i.rev
  invFun x i := x i.rev
  left_inv x := by funext i; simp
  right_inv x := by funext i; simp

theorem pack_sum (k : ℕ) (x : Binary.Bits k) :
    pack k (reverseBits k x) = ∑ i, (x i).val*2^(i.val) := by
  induction k with
  | zero => simp [pack]
  | succ k ih =>
    let y : Binary.Bits k := fun i => x i.castSucc
    have ht : Fin.tail (reverseBits (k+1) x) = reverseBits k y := by
      funext i
      change x i.succ.rev = x i.rev.castSucc
      rw [Fin.rev_succ]
    rw [pack,ht,ih,Fin.sum_univ_castSucc]
    change (if x (Fin.rev 0)=0 then 0 else 2^k)+(∑ i : Fin k, (y i).val*2^i.val)=_
    rcases Binary.bit_cases (x (Fin.last k)) with hz|hz <;>
      simp [Fin.rev_zero,hz,y,Nat.add_comm]
    decide

theorem pack_loc (k : ℕ) (x : Binary.Bits k) :
    pack k (reverseBits k x) = (Binary.bits k).loc x := (pack_sum k x).trans (Binary.bits_loc k x).symm

theorem reverse_dot (k : ℕ) (u v : Binary.Bits k) :
    AdaptiveLinearCover.dot (reverseBits k u) (reverseBits k v) = Binary.dot u v := by
  exact Equiv.sum_comp Fin.revPerm (fun i => u i*v i)

theorem transformed (k : ℕ) (v : Binary.Bits k → ℂ) (u : Binary.Bits k) :
    AdaptiveLinearCover.walsh (fun s => ((Binary.bits k).tape v).look (pack k s) 0) (reverseBits k u) =
      (Binary.wal (Fin k) *ᵥ v) u := by
  change (∑ s, AdaptiveLinearCover.sign (AdaptiveLinearCover.dot (reverseBits k u) s) * _) =
    ∑ x, Binary.wal (Fin k) u x * v x
  rw [←Equiv.sum_comp (reverseBits k)]
  apply sum_congr rfl
  intro x _
  rw [pack_loc,Layout.read,Binary.wal_apply,reverse_dot]
  rfl

/-- This is exactly the verifier's WalshBridge.walsh output expression on bits k. -/
theorem canonical_tape (k : ℕ) (v : Binary.Bits k → ℂ) (Z : Tape ℂ) (hZ : Z.len=2^k)
    (he : ∀ u : AdaptiveLinearCover.Bits (Fin k), Z.look (pack k u) 0 =
      AdaptiveLinearCover.walsh (fun x => ((Binary.bits k).tape v).look (pack k x) 0) u) :
    Z=(Binary.bits k).tape (Binary.wal (Fin k) *ᵥ v) := by
  apply Layout.verify _ _ 0 _ hZ
  intro u
  rw [←pack_loc]
  exact (he _).trans (transformed k v u)

/-- The direct finite cutoff and completed scheduled traversal use the same
canonical input and output encoding. -/
theorem direct_canonical (k : ℕ) (v : Binary.Bits k → ℂ) :
    iterLayers 1 ((Binary.bits k).tape v) k = (Binary.bits k).tape (Binary.wal (Fin k) *ᵥ v) := by
  apply canonical_tape k v _ (AdaptiveSignedRoutingRAM.Butterfly.iterLayers_len ..)
  intro u
  simpa using FlatLabelConvolutionRAM.flat_walsh k 1 ((Binary.bits k).tape v) (by simp [Layout.tape]) 0 (by decide) u

end
end AdaptiveDFT.FlatMiddleCanonicalRAM


