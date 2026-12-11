-- Prove2me | Definitions.hex_28.hex_ef.Def_SQChunk074lh
-- name    : SQChunk074lh
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:54:53.529603+00:00
-- url     : https://prove2.me/theorems/28ef5d35-8a78-505b-b9a8-2674c11291df
-- title:
--   SQChunk074lh
-- statement:
--   SQChunk074lh is the next block chunk after SQChunk074lg in the square-exponent development (chain ...lf->lg->lh). Its sole first import is the published SERVER module Definitions.Def_SQChunk074lg (PUBLISHED run519 1st poll, job 92901c00-0ca7-4e94-b6e8-a09dff256d5b, theorem_id 063c7900-4830-5c06-98ca-25c596f2c7fe, server sha c6ff6a86 == posted; server name verified from lg submit metadata = SQChunk074lg exactly as staged L1). Bytes verbatim from prestage keeper; hb-free, zero local notation, no waiver this turn (future waiver ledger: 074lc done; 075a hb750k+075b hb900k CONFIRMED embed verbatim; 081a hb550000->parent_ext CONFIRMED-NECESSARY embed verbatim per report-sq081waivers.md re-trial-5; 076b/c/d+077c UNNECESSARY gate-options; 078d/097a re-trials check before their turns only, never strip/raise). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/local notation absent); gate519 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074lh (4.0s) WALL 8.48s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox byte-identical, sha asserted; sandbox-clear 0s, cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/sq074lh-prestage/Def_SQChunk074lh/metadata.json (f466cd30).

import Definitions.hex_06.hex_3c.Def_SQChunk074lg

set_option autoImplicit false

/-!
# A sequence of encoded phases

The bound on elementary coefficients stays fixed across concatenation.
The rate and additive loss compose affinely. Separate limits keep long
addresses out of the polynomial charged at every block.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent
open Assembly Packing

variable {F : Type} [Field F] {x y : Wire}

/-- The indices are incoming and outgoing core degrees and neighbor
widths, subdivision, step count, and the two affine coefficients. -/
inductive Sequence (F : Type) [Field F] (K : ℕ) :
    ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → ℝ → ℝ → Prop
  | one {Δ Δ' d d' b k ρ C} : Phase F Δ Δ' d d' b k ρ C →
      0 < b → 0 < k → k ≤ K → 0 ≤ ρ → 0 ≤ C → 4 + ρ + C ≤ K →
      Sequence F K Δ Δ' d d' b 1 ρ C
  | comp {Δ Δ' Δ'' d d' d'' b b' n n' ρ ρ' C C'} :
      Sequence F K Δ Δ' d d' b n ρ C → Sequence F K Δ' Δ'' d' d'' b' n' ρ' C' →
      Sequence F K Δ Δ'' d d'' (b * b') (n + n') (ρ' * ρ) (ρ' * C + C')
  | relax {Δ Δ' Δ'' d d' d'' b n ρ ρ' C C'} :
      Sequence F K Δ Δ' d d' b n ρ C → Δ' ≤ Δ'' → d' ≤ d'' → ρ ≤ ρ' → C ≤ C' →
      Sequence F K Δ Δ'' d d'' b n ρ' C'

structure Limits where
  m : ℕ
  steps : ℕ
  w : ℕ
  r : ℕ
  K : ℕ
  A : ℕ
  start : Budget
  σ : ℝ

namespace Limits
variable (L : Limits)
def extra := (3 * L.A ^ L.K) ^ L.K
def maxTag := L.start.tag + L.steps * L.extra
def code := (1 + L.maxTag) * L.extra
def small := 4 * L.A ^ L.K + L.code + L.maxTag
def host := L.m + L.steps * (L.r + L.K)
def seats (h : ℕ) := L.m + h + L.steps * L.K
def cost (h : ℕ) :=
  2 ^ L.host * (100 + L.w + L.small) ^ L.K + 2 ^ (L.seats h) * L.small ^ L.K
end Limits

variable (S : Setup F x y) (L : Limits)

/-- Uniform headroom, established once for the whole sequence. -/
structure Enough : Prop where
  trivalent : S.G.Trivalent
  zpos : 0 < S.z
  names : S.e ≤ 3 * L.w
  positive : 0 < L.K
  height : L.steps * L.r ≤ S.h
  room : L.K ≤ 2 ^ L.r
  lower : L.w ≤ L.m
  upper : L.host + L.K * (S.h + 1) ≤ 2 * L.w
  basic : 100 + 2 ^ L.r + S.h + Nat.clog 2 (1 + S.U) + 2 ^ S.discount +
    L.K ^ L.steps * L.start.load + S.d ≤ L.A
  logarithm : Nat.clog 2 (1 + L.code) ≤ L.A ^ L.K
  labels : L.small ^ L.K ≤ L.w / 4
  origins : 3 * (L.K ^ L.steps * L.start.reach) ≤ S.d
  history : (L.K ^ L.steps : ℕ) * (L.start.mass + L.start.width + (S.fringe.Z + L.σ)) ≤ S.cap
  slack : ((L.K * (L.K ^ L.steps * L.start.load * S.z) * 2 ^ (L.seats S.h) : ℕ) : ℝ) ≤ L.σ * (2 : ℝ) ^ L.r

/-- Invariants after exactly `i` elementary steps. -/
structure Inside (T : Template F) (P : Budget) (u d i : ℕ) : Prop where
  height : T.scheme.h + i * L.r = S.h
  lower : L.w ≤ T.scheme.m
  upper : T.scheme.m ≤ L.m + i * (L.r + L.K)
  degree : T.scheme.d ≤ d
  core : T.full = false
  single : T.scheme.k = 0
  spans : 2 ^ T.scheme.e ≤ L.A ^ L.K
  counters : T.count ≤ L.A ^ L.K
  bits : T.scheme.ℓ ≤ L.code
  tag : P.tag ≤ L.start.tag + i * L.extra
  capacity : u ≤ P.load * S.z
  load : P.load ≤ L.K ^ i * L.start.load
  reach : 0 < P.reach
  origins : P.reach ≤ L.K ^ i * L.start.reach
  width : 0 ≤ P.width
  mass : 0 ≤ P.mass
  potential : P.mass + P.width + (S.fringe.Z + L.σ) ≤
    (L.K ^ i : ℕ) * (L.start.mass + L.start.width + (S.fringe.Z + L.σ))

structure Completion (T : Template F) (P : Budget) (u v Δ Δ' d' i n : ℕ) (ρ C : ℝ) where
  next : Template F
  budget : Budget
  inside : Inside S L next budget v d' (i + n)
  width : budget.width ≤ ρ * P.width + C * (S.fringe.Z + L.σ)
  labels : Finset (Table F)
  few : labels.card ≤ n * L.small ^ L.K
  small : ∀ k ∈ labels, Processor.arity k ≤ L.small ^ L.K
  scale : ℕ
  size : ℕ
  cost : size ≤ n * L.cost S.h
  transfer : Transforms F scale (Allowed F L.w ∪ (labels : Set (Table F)))
    (frame S T u Δ P) (frame S next v Δ' budget) size

end OAI.LinearAlgebra.MatrixExponent.BatchDescent
end


