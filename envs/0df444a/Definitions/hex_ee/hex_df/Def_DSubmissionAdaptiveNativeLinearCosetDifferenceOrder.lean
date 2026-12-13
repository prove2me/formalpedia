-- Prove2me | Definitions.hex_ee.hex_df.Def_DSubmissionAdaptiveNativeLinearCosetDifferenceOrder
-- name    : DSubmissionAdaptiveNativeLinearCosetDifferenceOrder
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-13T18:46:40.527604+00:00
-- url     : https://prove2.me/theorems/eedf9bf6-0736-5a01-a967-964d33c7a44b
-- title:
--   D module Submission.AdaptiveNative.LinearCosetDifferenceOrder
-- statement:
--   Modules of the exact DFT construction in the RAM model whose worst-case work is little-o of the submitted envelope n*sqrt(log n)*exp(cubeUpper*sqrt(log log n)). mvp593/math exact-dft (Bebel).
-- source:
--   mvp593/math exact-dft/publish (Apache-2.0; Joseph Bebel adaptive construction, AnanasClassic RAM template, Gigabyte0x1337 wrapper). Retargeted v4.34.1->v4.33.1 (ite/dite/prod renames, measurable_pi_iff, finsum_le_finsum', List dedup/get_inj renames, closureCommRingOfComm fun-form, Classical.not_imp, idxOf bif fixes, heartbeat bumps).

import Definitions.hex_7d.hex_c6.Def_DSubmissionAdaptiveNativeLinearCoverInitialRAM
import Definitions.hex_64.hex_48.Def_DSubmissionAdaptiveNativeFlatLabelConvolutionRAM

set_option autoImplicit true
set_option maxHeartbeats 2000000

/-! # Packed addresses for the product of pivot-deleted binary letters

The last product component runs fastest. Within each component the
least nonpivot letter bit runs fastest. The flat Walsh address reads
its coordinates high bit first. -/

namespace AdaptiveDFT.LinearCosetDifferenceOrder
open AdaptiveLinearCover FlatLabelConvolutionRAM OAI.PowerSaving
noncomputable section
variable {s k : ℕ}

def order (p : Fin s → Fin (k+1)) : Fin (s*k) ≃ FreeBit p :=
  finProdFinEquiv.symm.trans ((Equiv.sigmaEquivProdOfEquiv
    (fun i => (finSuccAboveEquiv (p i)).symm.trans Fin.revPerm)).symm)

def coordinates (p : Fin s → Fin (k+1)) (u : Bits (Fin (s*k))) : Bits (FreeBit p) :=
  u ∘ (order p).symm

theorem pack_loc (n : ℕ) (u : Bits (Fin n)) :
    pack n u = (Binary.bits n).loc (fun i => u i.rev) := by
  rw [Binary.bits_loc]
  induction n with
  | zero => simp [pack]
  | succ n ih =>
    rw [pack, ih (Fin.tail u), Fin.sum_univ_castSucc]
    simp only [Fin.rev_castSucc, Fin.rev_last, Fin.val_last, Fin.val_castSucc, Fin.tail]
    rcases (show ∀ x : Bit, x=0 ∨ x=1 by decide) (u 0) with h|h <;> simp [h,add_comm]
    decide

theorem pack_read (n : ℕ) (u : Bits (Fin n)) (j : Fin n) :
    (pack n u / 2^j.rev.val)%2 = (u j).val := by
  rw [pack_loc, Binary.bits_div]
  simp

def exponent (s k i pivot j : ℕ) := (s-1-i)*k + (if j < pivot then j else j-1)

def hole (p : Fin s → Fin (k+1)) (u : Bits (Fin (s*k))) : Tuple s (k+1) :=
  fun i j => if h : j=p i then 0 else coordinates p u ⟨i,⟨j,h⟩⟩

theorem slot_exponent (p : Fin s → Fin (k+1)) (i : Fin s) (j : Fin (k+1)) (h : j ≠ p i) :
    ((order p).symm ⟨i,⟨j,h⟩⟩).rev.val = exponent s k i (p i) j := by
  obtain ⟨r,hr⟩ := (finSuccAboveEquiv (p i)).surjective ⟨j,h⟩
  have hj : (p i).succAbove r = j := congrArg Subtype.val hr
  have hs : (order p).symm ⟨i,⟨j,h⟩⟩ = finProdFinEquiv (i,r.rev) := by
    change finProdFinEquiv (i,((finSuccAboveEquiv (p i)).symm ⟨j,h⟩).rev) = _
    rw [← hr,Equiv.symm_apply_apply]
  rw [hs, Fin.val_rev]
  change s*k-(r.rev.val+k*i.val+1) = _
  rw [Fin.val_rev]
  have hi := i.isLt
  have hR := r.isLt
  have e : (s-1-i.val)*k + (i.val+1)*k = s*k := by
    rw [← Nat.add_mul]; congr 1; omega
  simp only [Nat.add_mul,one_mul] at e
  unfold exponent
  by_cases hx : r.castSucc < p i
  · rw [Fin.succAbove_of_castSucc_lt _ _ hx] at hj
    subst j
    simp only [Fin.val_castSucc]
    have hx' : r.val < (p i).val := hx
    rw [if_pos hx',Nat.mul_comm k i.val]
    omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt hx)] at hj
    subst j
    simp only [Fin.val_succ,Nat.add_sub_cancel]
    have hx' : ¬ r.val+1 < (p i).val := by change ¬ r.val < (p i).val at hx; omega
    rw [if_neg hx',Nat.mul_comm k i.val]
    omega

theorem hole_read (p : Fin s → Fin (k+1)) (u : Bits (Fin (s*k))) (i : Fin s) (j : Fin (k+1)) :
    (hole p u i j).val = if j=p i then 0 else
      pack (s*k) u / 2^(exponent s k i (p i) j) % 2 := by
  by_cases h : j=p i
  · simp [hole,h]
  · simp only [hole,dif_neg h,if_neg h,coordinates,Function.comp_apply]
    rw [← slot_exponent p i j h,pack_read]

def translated (a : Tuple s (k+1)) (p : Fin s → Fin (k+1))
    (hp : ∀ i, a i (p i)=1) (u : Bits (Fin (s*k))) : AdaptiveLinearCondition.Difference s (k+1) :=
  fun i => ⟨(pivotChart a p (coordinates p u)+representative p) i,by
    intro hz
    have h := congrFun (colour_of_label a p hp (fun _ => 1) (coordinates p u)) i
    change dot (a i) (pivotChart a p (coordinates p u) i + (fun j => 1 * representative p i j)) = 1 at h
    simp only [one_mul] at h
    change (pivotChart a p (coordinates p u)) i + representative p i = 0 at hz
    rw [hz] at h
    simp [dot] at h⟩

theorem translated_read (a : Tuple s (k+1)) (p : Fin s → Fin (k+1))
    (hp : ∀ i, a i (p i)=1) (u : Bits (Fin (s*k))) (i : Fin s) (j : Fin (k+1)) :
    ((translated a p hp u i).val j).val = if j=p i then
      (dot (a i) (hole p u i)+1).val else (hole p u i j).val := by
  change ((hole p u i j + dot (a i) (hole p u i) * representative p i j) + representative p i j).val = _
  by_cases h : j=p i <;> simp [h,representative,hole]

end
end AdaptiveDFT.LinearCosetDifferenceOrder


