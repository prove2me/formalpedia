-- Prove2me | Definitions.hex_b9.hex_19.Def_WSubmissionThreeSumTernaryExtensionDecoded
-- name    : WSubmissionThreeSumTernaryExtensionDecoded
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-14T12:12:52.200813+00:00
-- url     : https://prove2.me/theorems/b919520b-ff40-56cb-a548-b6b3f81ef55f
-- title:
--   W module Submission.ThreeSum.TernaryExtensionDecoded
-- statement:
--   Deterministic integer 3SUM in O(n^1.9202794081847461) word-RAM time: a single word-RAM program decides 3SUM on every instance, and for every kappa its running time is O(n^r) with r = 19202794081847461/10^16 on inputs of polynomial magnitude, for all sufficiently large word sizes. The internal threshold is 1920279408184742288378697551909589122/10^36, strictly below the stated rational. mvp593/math 3sum.
-- source:
--   mvp593/math 3sum/publish (Apache-2.0; Wang Jiong-han weighted cache, c0ldzy17/floration ternary construction, Wharton/Bojnal; benchmark Alman-Vassilevska Williams via Anthropic). Lean v4.33.1 native. Internal exponent 1920279408184742288378697551909589122/10^36; mission specialization at 19202794081847461/10^16 by norm_num.

import Definitions.hex_f5.hex_90.Def_WSubmissionThreeSumTernaryExtensionRelations
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/

/-! Physical coefficient decoding agrees with the actual quotient-field basis. -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding

open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem encode_digit {f : (ZMod p)[X]} (hf : f.Monic) (x : AdjoinRoot f)
    (i : Fin f.natDegree) :
    encode hf x/p^i.val%p=((coefficients hf) x i).val := by
  let xs := List.ofFn fun j => ((coefficients hf) x j).val
  have hb : ∀ n∈xs, n<p := by
    intro n hn
    obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hn
    exact ZMod.val_lt _
  have hh : (xs.drop i.val).head?=some (((coefficients hf) x i).val) := by
    simp [xs,List.head?_drop,List.getElem?_ofFn,i.isLt]
  change Nat.ofDigits p xs/p^i.val%p=_
  rw [Nat.ofDigits_div_pow_eq_ofDigits_drop i.val (Fact.out : p.Prime).pos xs hb,
    Nat.ofDigits_mod_eq_head!,List.head!_of_head? hh,Nat.mod_eq_of_lt (ZMod.val_lt _)]

theorem decode_encoded {f : (ZMod p)[X]} (hf : f.Monic) (x : AdjoinRoot f) :
    (fun i : Fin f.natDegree => ((encode hf x/p^i.val%p : ℕ) : ZMod p))=
      coefficients hf x := by
  funext i
  rw [encode_digit]
  exact ZMod.natCast_zmod_val _

theorem mk_decoded {f : (ZMod p)[X]} (hf : f.Monic) (x : AdjoinRoot f) :
    AdjoinRoot.mk f (vectorPolynomial
      (fun i : Fin f.natDegree => ((encode hf x/p^i.val%p : ℕ) : ZMod p)))=x := by
  rw [decode_encoded]
  apply (coefficients hf).injective
  exact coefficients_mk_vector hf _

theorem quotient_product_of_relation {f : (ZMod p)[X]} (hf : f.Monic)
    (x y : AdjoinRoot f) (h r : Fin f.natDegree → ZMod p)
    (hr : remainderRelation (coefficients hf x) (coefficients hf y) h r) :
    coefficients hf (x*y)=r := by
  simpa only [LinearEquiv.symm_apply_apply] using
    remainderRelation_correct hf (coefficients hf x) (coefficients hf y) h r hr

end ThreeSum.TernaryExtensionEncoding
/- Copyright (c) 2026 Max Petersen (@mvp593). Apache-2.0; see LICENSE and NOTICE. -/


