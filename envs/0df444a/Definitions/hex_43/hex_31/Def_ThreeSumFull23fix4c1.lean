-- Prove2me | Definitions.hex_43.hex_31.Def_ThreeSumFull23fix4c1
-- name    : ThreeSumFull23fix4c1
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T12:18:02.879147+00:00
-- url     : https://prove2.me/theorems/43313912-f0d5-55c2-b414-07b3a0f81b39
-- title:
--   ThreeSumFull23fix4c1
-- statement:
--   ThreeSumFull23fix4c1 is the first finer split piece of chunk 23fix4c in the three-sum / APSP development, importing the published server module Def_ThreeSumFull23fix4b. It carries the LightExtensionQuotientPredicate definitions preamble (Layout, header/body encodings, time/word bounds and digits) preserved verbatim from the keeper body modulo the recorded heartbeat removal. $$\mathrm{ThreeSum}$$ Formalization Note: Definitions-chunk submission; first import Definitions.Def_ThreeSumFull23fix4b SERVER (PUBLISHED run461, job 95983419, sha 6e1e5eba) plus keeper Mathlib imports verbatim; maxHeartbeats ZERO hits in c1 (keeper 3000000 line removed removal-first, c1 has 0 sanctioned 1800000 lines; the single 1800000 sanctioned line belongs to c2 only); FULL expanded guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prelude/native_decide/sorry/admit absent); continuation keeper report-23fix4cscrub.md COMPLETE S5/S6 (c1 EXIT0 10s keeper); gate478 own olean-deleted rebuild EXIT0 Built 3.2s WALL ~6s pinned v4.33.1 shared-cache threesum sandbox, FULL64 recomputed fresh == a7466e14; keeper original 23fix4c b3fcd044 with 3000000 line NEVER posted.

import Definitions.hex_30.hex_45.Def_ThreeSumFull23fix4b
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
/-! unit: Submission.ThreeSum.LightExtensionQuotientPredicate (from Submission/Submission/ThreeSum/LightExtensionQuotientPredicate.lean) -/

namespace ThreeSum.LightExtensionQuotientPredicate
open Light
set_option maxRecDepth 5000

structure Layout where
  p : ℕ
  dim : ℕ
  powers : ℕ
  a : ℕ
  b : ℕ
  modulus : ℕ
  h : ℕ
  remainder : ℕ
  productWork : ℕ
  sumWork : ℕ

-- The structure fields are ordinary runtime header words.
def header (C : Layout) : List ℤ :=
  [C.p,C.dim,C.powers,C.a,C.b,C.modulus,C.h,C.remainder,C.productWork,C.sumWork]

def get (offset : ℕ) : Expr := M ((Expr.op Op.add (v 2 ) ( k offset)))

def body (pDecode pCore : ℕ) : Stmt :=
  (Stmt.seq (
  .call pDecode [get 1,get 0,v 0,get 2,k 0,k 1,get 6,get 1] 3 ) (Stmt.seq (
  .call pDecode [(Expr.op Op.mul (k 2 ) ( get 1)),get 0,v 1,get 2,k 0,k 1,get 7,(Expr.op Op.mul (k 2 ) ( get 1))] 3 ) (
  .call pCore [get 3,get 4,get 6,get 5,get 7,get 1,get 0,get 8,get 9] 0
)))

def time (d p u v : ℕ) : ℕ := LightCoefficientDecode.time d u+
  LightCoefficientDecode.time (2*d) v+LightPolynomialQuotientCheck.time d p+500

def word (d p u v : ℕ) : ℕ := LightCoefficientDecode.word d p u 0 1+
  LightCoefficientDecode.word (2*d) p v 0 1+LightPolynomialQuotientCheck.word d p+100

theorem time_mono {d p u v U V : ℕ} (hu : u≤ U) (hv : v≤ V) :
    time d p u v≤ time d p U V := by
  unfold time LightCoefficientDecode.time LightRadixDigit.time
  gcongr

theorem word_mono {d p u v U V : ℕ} (hu : u≤ U) (hv : v≤ V) :
    word d p u v≤ word d p U V := by
  unfold word LightCoefficientDecode.word
  omega

def digits (p code : ℕ) (i : ℕ) : ℕ := LightCoefficientDecode.digit p code i

noncomputable def result (C : Layout) (x y f : ℕ → ℕ) (u v : ℕ) : ℤ :=
  LightPolynomialProductCheck.flag C.p x y
    (LightPolynomialQuotientCheck.expected C.p C.dim (digits C.p u) f (digits C.p v))
    C.dim C.dim (2*C.dim)

structure Procs (P : Program) (main : ℕ) where
  decode : ℕ
  digit : ℕ
  divide : ℕ
  core : ℕ
  mainBody : P[main]?=some (body decode core)
  decodeBody : P[decode]?=some (LightCoefficientDecode.body digit)
  digitBody : P[digit]?=some (LightRadixDigit.body divide)
  divideBody : P[divide]?=some LightSmallDivide.body
  coreProcs : LightPolynomialQuotientCheck.Procs P core

end ThreeSum.LightExtensionQuotientPredicate
end


