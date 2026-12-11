-- Prove2me | Definitions.hex_3d.hex_f6.Def_ThreeSumFull23fix4e1
-- name    : ThreeSumFull23fix4e1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:34:26.852766+00:00
-- url     : https://prove2.me/theorems/3df68605-3fe9-5f65-b9b7-273f248b763c
-- title:
--   ThreeSumFull23fix4e1
-- statement:
--   ThreeSumFull23fix4e1 is the next piece after ThreeSumFull23fix4d2 in the three-sum development (ternary extension search correctness and encoding), in a fresh handoff directory under the exact server definition name ThreeSumFull23fix4e1. Its sole first import is the published SERVER module Definitions.Def_ThreeSumFull23fix4d2 (PUBLISHED run513 3rd poll, job 48b7bb0d-bd49-471a-88bf-5f95b97dbea2, theorem_id 97f9f2ff-17e3-5aad-bd63-87c277ee3311, server sha abd06aed == posted). The bytes are the sandbox-only staged e1 bytes held unposted in run513 (c961772c, 3660B); posting them now in this new handoff dir/name is not a repost, as verified absent from harvest514. The keeper maxHeartbeats line was removed first (removal-first, hb NONE). Formalization Note: Definitions-chunk submission; sole L1 import Definitions.Def_ThreeSumFull23fix4d2 SERVER exact per metadata; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats absent); gate514 own olean-deleted rebuild EXIT0 Built Definitions.Def_ThreeSumFull23fix4e1 (4.8s) WALL 7.54s <=180s pinned v4.33.1 shared-cache threesum sandbox (sandbox byte-identical, sha asserted; sandbox-clear 0s, cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/three-sum-23fix4e1-successor/metadata.json (c961772c).

import Definitions.hex_97.hex_f9.Def_ThreeSumFull23fix4d2


import Mathlib
import Mathlib.Tactic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Int.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Int.Lemmas
import Mathlib.Algebra.Polynomial.OfFn
import Mathlib.FieldTheory.Finite.GaloisField

set_option autoImplicit false

section
/-! unit: Submission.ThreeSum.TernaryExtensionSearchCorrect (from Submission/Submission/ThreeSum/TernaryExtensionSearchCorrect.lean) -/

noncomputable section
namespace ThreeSum.TernaryExtensionEncoding
open Polynomial
variable {p : ℕ} [Fact p.Prime]

theorem quotient_code_exists {f : (ZMod p)[X]} (hf : f.Monic)
    (hd : 0< f.natDegree) {c : ℕ} (hc : c< p^f.natDegree)
    (hm : monicOfCode (p := p) f.natDegree c=f) (x y : ℕ) :
    ∃ h < p^f.natDegree, ∃ r < p^f.natDegree,
      LightPolynomialProductCheck.Valid p (codeDigits (p := p) x) (codeDigits (p := p) y)
        (LightPolynomialQuotientCheck.expected p f.natDegree (codeDigits (p := p) h)
          (codeDigits (p := p) (c+p^f.natDegree)) (codeDigits (p := p) r))
        f.natDegree f.natDegree (2*f.natDegree) := by
  obtain ⟨h,r,hr⟩ := remainderRelation_exists hf hd
    (coefficientVector f.natDegree x) (coefficientVector f.natDegree y)
  refine ⟨coefficientCode h,coefficientCode_lt h,coefficientCode r,coefficientCode_lt r,?_⟩
  apply (quotient_check_iff hc (coefficientCode_lt r) _ _).mpr
  rw [arrayPolynomial_digits,arrayPolynomial_digits,coefficientVector_code,
    coefficientVector_code,hm]
  exact hr

theorem quotient_code_correct {f : (ZMod p)[X]} (hf : f.Monic)
    {c x y h r : ℕ} (hc : c< p^f.natDegree) (hx : x< p^f.natDegree)
    (hy : y< p^f.natDegree) (hr : r< p^f.natDegree)
    (hm : monicOfCode (p := p) f.natDegree c=f)
    (hg : LightPolynomialProductCheck.Valid p (codeDigits (p := p) x) (codeDigits (p := p) y)
      (LightPolynomialQuotientCheck.expected p f.natDegree (codeDigits (p := p) h)
        (codeDigits (p := p) (c+p^f.natDegree)) (codeDigits (p := p) r))
      f.natDegree f.natDegree (2*f.natDegree)) :
    encode hf ((encodedEquiv hf).symm ⟨x,hx⟩*(encodedEquiv hf).symm ⟨y,hy⟩)=r := by
  have hg' := (quotient_check_iff hc hr _ _).mp hg
  rw [arrayPolynomial_digits,arrayPolynomial_digits,hm] at hg'
  have hrel : remainderRelation
      (coefficients hf ((encodedEquiv hf).symm ⟨x,hx⟩))
      (coefficients hf ((encodedEquiv hf).symm ⟨y,hy⟩))
      (coefficientVector f.natDegree h) (coefficientVector f.natDegree r) := by
    rw [decode_field_code,decode_field_code]
    exact hg'
  have hh := quotient_product_of_relation hf _ _ _ _ hrel
  have he := congrArg (coefficientCode (p := p)) hh
  rw [code_coefficientVector hr] at he
  exact he

theorem factor_nohit_iff {d e c : ℕ} (hd : 0< d) (he : 0< e) (hed : e< d)
    (hc : c< p^d) :
    (∀ u < p^e, ∀ v < p^(d-e),
      ¬LightPolynomialProductCheck.Valid p (codeDigits (p := p) (u+p^e))
        (codeDigits (p := p) (v+p^(d-e))) (codeDigits (p := p) (c+p^d))
        (e+1) (d-e+1) (2*d)) ↔
    ∀ (a : Fin e → ZMod p) (b : Fin (d-e) → ZMod p),
      monicCandidate a*monicCandidate b≠monicOfCode d c := by
  constructor
  · intro h a b
    have hh := h (coefficientCode a) (coefficientCode_lt a)
      (coefficientCode b) (coefficientCode_lt b)
    intro hab
    apply hh
    apply (factor_check_iff hd hed hc (coefficientCode_lt a) (coefficientCode_lt b)).mpr
    simpa only [monicOfCode,coefficientVector_code] using hab
  · intro h u hu v hv hg
    exact h _ _ ((factor_check_iff hd hed hc hu hv).mp hg)

end ThreeSum.TernaryExtensionEncoding
end


