-- Prove2me | Definitions.hex_8e.hex_58.Def_SQChunk074kl
-- name    : SQChunk074kl
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:47:27.865182+00:00
-- url     : https://prove2.me/theorems/8e58a6c6-6fbf-5fc2-8881-5948e11ad7a1
-- title:
--   SQChunk074kl
-- statement:
--   SQChunk074kl is a chunk of the square-exponent matrix development, importing only the published server module Def_SQChunk074kk. It gives a common description for all branches of one wire-saving step in the batch-descent beat phase. $$\mathrm{receipts}$$ The unit statements are preserved verbatim from the keeper chunk. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kk (job 554c4eeb PUBLISHED run459, tid 0b02ada9, server sha 2dcdb2fb); envelope audited sole-import kk with transitive kj/ki chain via kk; body verbatim keeper; maxHeartbeats absent; universe-annotation zero.

import Definitions.hex_0b.hex_02.Def_SQChunk074kk

set_option autoImplicit false

/-! unit 2: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat.HeaderCost -/

/-! # A common description for all branches of one wire-saving step -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Assembly Assembly.History
open scoped Classical
variable {F : Type} [Field F] {x y : Wire} (P : Gadget F)
  (S : Setup F x y) (T : Template F) (z : ℕ) (hz : 0 < z) (Δ : ℕ) (R : Budget) (a : ℕ)

def k := Nat.clog 2 (256 * (coreBins Δ + 1))
def b := Nat.clog 2 (Fintype.card (Branches.Tag P))
def gain := 10 * (4 * Δ) ^ 300 * 2 ^ (k Δ)
def e := Nat.clog 2 (gain Δ * R.load)
def c := Nat.clog 2 (2 ^ S.discount * (gain Δ * R.load) * S.U + 1)

abbrev meter := Template.Meter.bounded (c S Δ R) 1 (1 / (2 : ℝ) ^ S.discount)
abbrev book := Book.make T.scheme P z hz T.order {S.U}
abbrev cap := (book P S T z hz).overhead (e Δ R) + R.tag * (2 ^ S.discount * (gain Δ * R.load))
abbrev next := T.after a Δ (degreeBound S T Δ) (book P S T z hz) (e Δ R)
  (cap P S T z hz Δ R) (meter S Δ R)
abbrev added := (Post.headerFmt (T.degree a Δ (degreeBound S T Δ)) (e Δ R)
  (book P S T z hz).d).width + (book P S T z hz).overhead (e Δ R)

theorem choices : Fintype.card (Branches.Tag P) ≤ 2 ^ (b P) := Nat.le_pow_clog (by decide) _

theorem bins : 256 * (coreBins Δ + 1) ≤ 2 ^ (k Δ) := Nat.le_pow_clog (by decide) _

theorem positive : 1 ≤ k Δ := by
  have := bins Δ
  by_contra! h
  rw [show k Δ = 0 by omega, pow_zero] at this
  omega

omit [Field F] in
theorem degree_le : Δ ≤ degreeBound S T Δ :=
  (Nat.le_add_right _ _).trans (Nat.le_add_right _ _)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end

/-! # Format widths and hardware costs for one batch step -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Assembly Coloring
variable {F : Type} [Field F] {x y : Wire} (P : Gadget F)
  (S : Setup F x y) (T : Template F) (z : ℕ) (hz : 0 < z) (Δ : ℕ) (R : Budget) (r : ℕ)

local notation "a" => (T.scheme.h - r)
local notation "n" => (T.scheme.h - a)
local notation "C" => degreeBound S T Δ
local notation "m" => T.scheme.m
local notation "d" => T.scheme.d
local notation "q" => ((d + 1) * n)
local notation "Y" => next P S T z hz Δ R a
local notation "M" => book P S T z hz
local notation "𝓔" => e Δ R
local notation "𝓒" => cap P S T z hz Δ R
local notation "𝓚" => meter S Δ R

abbrev In := (S.format T).pair (T.Candidate a (b P))
abbrev Saved := Trail.source T.scheme S.h S.d S.e
abbrev Mid := (T.Headed a (b P) Δ C).pair (Saved S T)

def accessCost (j v : ℕ) := 1000000 * 2 ^ j * (j + v + 1)
def parcel := (Group.Parcel d a n T.count).width
def labels := (Window.LabelSet a n).width
def walk := 2 ^ a * (Window.Walks 8 d (T.WithCount a (b P))).width
def origin := (Trail.rowFormat T.scheme S.h S.d S.e).width
def precision := T.size a + 2 ^ (Window.Tile.radius d + (n + 1)) + 2 ^ (T.degree a Δ C)
def profile := 2 ^ (b P) + 4 * P.b

def prepareCost := T.prepareCost a (b P) (parcel T r) (accessCost (m + q) (parcel T r))
  (labels T r) (accessCost (m + d) (labels T r))
def headedCost := T.headedCost a (b P) Δ C (profile P)
def issueCost := T.issueCost a (b P) Δ C M 𝓔 𝓒 𝓚 (T.Pointers 𝓔)
  (walk P T r) (accessCost (m + d) (walk P T r)) (precision S T Δ r)

def markWidth := (T.PollRow a (b P)).width + (Side.Input (n + T.scheme.e) (b P)).width
def issueWidth := T.issueWidth a (b P) Δ C M 𝓔 𝓒 𝓚 (T.Pointers 𝓔)
def arity := T.arity a (b P) + markWidth P T r + issueWidth P S T z hz Δ R r + 2 * (Y).scheme.ℓ

def firstCost := 100 * (In P S T r).width + prepareCost P T r + headedCost P S T Δ r
def secondCost := 100 * (Mid P S T Δ r).width + issueCost P S T z hz Δ R r +
  Trail.gatherBound T.scheme (Y).scheme S.h S.d S.e (origin S T) (accessCost (m + d) (origin S T)) +
  Trail.carryCost T.scheme (Y).scheme (d + 1) S.h S.d S.d S.e (Mid P S T Δ r) (Y).format
def totalCost := firstCost P S T Δ r + secondCost P S T z hz Δ R r +
  4 * (T.Candidate a (b P)).width + Snapshot.sweepCost S Y

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


