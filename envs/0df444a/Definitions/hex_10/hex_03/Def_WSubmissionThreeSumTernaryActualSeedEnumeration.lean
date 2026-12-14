-- Prove2me | Definitions.hex_10.hex_03.Def_WSubmissionThreeSumTernaryActualSeedEnumeration
-- name    : WSubmissionThreeSumTernaryActualSeedEnumeration
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T20:50:45.765795+00:00
-- url     : https://prove2.me/theorems/10030e9e-76f3-5cd6-b8cd-6ec259f2270b
-- title:
--   W module Submission.ThreeSum.TernaryActualSeedEnumeration
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_f7.hex_74.Def_WSubmissionThreeSumTernaryOriginalKeyCodes
import Definitions.hex_fc.hex_08.Def_WSubmissionThreeSumLightExtensionSeedMatrix
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

noncomputable section
namespace ThreeSum.TernaryActualSeedEnumeration
open TernaryExtensionEncoding Polynomial
open scoped BigOperators
variable {p : ℕ} [Fact p.Prime] {f : (ZMod p)[X]}
variable [Fact (Irreducible f)] [Fintype (AdjoinRoot f)]
set_option maxHeartbeats 2000000

def equiv (hf : f.Monic) : (AdjoinRoot f×AdjoinRoot f) ≃ Fin ((p^f.natDegree)*(p^f.natDegree)) :=
  (Equiv.prodCongr (encodedEquiv hf) (encodedEquiv hf)).trans finProdFinEquiv

theorem index_value (hf : f.Monic) (x y : AdjoinRoot f) :
    (equiv hf (x,y)).val=encode hf y+p^f.natDegree*encode hf x := rfl

theorem index_div (hf : f.Monic) (x y : AdjoinRoot f) :
    (equiv hf (x,y)).val/(p^f.natDegree)=encode hf x := by
  rw [index_value,Nat.add_mul_div_left _ _ (by have := (Fact.out : p.Prime).pos; positivity),
    Nat.div_eq_of_lt (encode_lt hf y),Nat.zero_add]

theorem index_mod (hf : f.Monic) (x y : AdjoinRoot f) :
    (equiv hf (x,y)).val%(p^f.natDegree)=encode hf y := by
  rw [index_value,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (encode_lt hf y)]

/-- The actual integer menu ordinal realizes the original extension-field
row, including its physical reversal of only the digit coordinates. -/
theorem matrix_row (hf : f.Monic) (hd : 0<f.natDegree) (J : ℕ)
    (x y : AdjoinRoot f) (i : Fin (J+2)) :
    LightExtensionSeedMatrix.value (encodedMul hf) (p^f.natDegree) p
      (equiv hf (x,y)).val (TernarySignedLayout.offset J i.val)=
      (TernaryOriginalRowMenu.seedRow (J+2) (constantCoefficient hf hd) (x,y)
        (digitOrder J i)).val := by
  unfold LightExtensionSeedMatrix.value
  rw [index_div,index_mod]
  exact trajectory_rowMenu hf hd (J+2) x y (digitOrder J i)

/-- Every seed counted in the average is visited once by the actual q²
integer loop, with no omitted or duplicated field pair. -/
theorem sum_rows (hf : f.Monic) (score : Fin ((p^f.natDegree)*(p^f.natDegree))→ℕ) :
    (∑ i, score i)=∑ seed : AdjoinRoot f×AdjoinRoot f, score (equiv hf seed) :=
  (Equiv.sum_comp (equiv hf) score).symm

 theorem exists_good (hf : f.Monic)
    (good : AdjoinRoot f×AdjoinRoot f→Prop) (h : ∃s, good s) :
    ∃i : Fin ((p^f.natDegree)*(p^f.natDegree)), good ((equiv hf).symm i) := by
  obtain ⟨s,hs⟩:=h
  exact ⟨equiv hf s,by simpa only [Equiv.symm_apply_apply] using hs⟩

end ThreeSum.TernaryActualSeedEnumeration
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


