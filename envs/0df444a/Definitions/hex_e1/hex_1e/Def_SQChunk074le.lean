-- Prove2me | Definitions.hex_e1.hex_1e.Def_SQChunk074le
-- name    : SQChunk074le
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:40:28.497213+00:00
-- url     : https://prove2.me/theorems/e11e51d0-754a-5f6b-b6a0-c07de3c85493
-- title:
--   SQChunk074le
-- statement:
--   SQChunk074le is the next block chunk after SQChunk074ld in the square-exponent development (chain la->lb->lc->ld->le). Its sole first import is the published SERVER module Definitions.Def_SQChunk074ld (PUBLISHED run515 2nd poll, job 77d293c8-2625-4d45-a19f-96a60be30522, theorem_id dfa365eb-de94-5290-a5ae-d35177a6e2a8, server sha 2745fc0c == posted). Bytes verbatim from prestage keeper; hb-free, no waiver this turn (le carries no maxHeartbeats line; lc waiver was lc-body only). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth absent); gate515 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074le (7.1s) WALL 10.55s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox byte-identical, sha asserted; sandbox-clear 55s, cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/sq074le-prestage/Def_SQChunk074le/metadata.json (e2edba7f).

import Definitions.hex_df.hex_a3.Def_SQChunk074ld

set_option autoImplicit false

/-! # Uniformizing the estimates for a wire-saving phase -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Assembly Coloring Phase
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ) (gate : Table F)

local notation "a" => (T.scheme.h - r)
local notation "Y" => next P S T z h.vpos Δ R a

theorem few : (tables h Δ gate).card ≤ 8 := by
  unfold tables
  iterate 3
    apply (Finset.card_insert_le _ _).trans
    apply Nat.add_le_add_right
  exact T.card_keys ..

theorem narrow (hg : Processor.arity gate = issueWidth P S T z h.vpos Δ R r)
    (t : Table F) (ht : t ∈ tables h Δ gate) : Processor.arity t ≤ arity P S T z h.vpos Δ R r := by
  simp only [tables, Finset.mem_insert] at ht
  unfold arity
  rcases ht with rfl | rfl | rfl | ht
  · rw [hg]; omega
  · simp only [Snapshot.sweepTable, Processor.arity, weightTable, Assembly.lookup, wd_word, Format.width_addr]
    omega
  · simp only [Template.markTable, Processor.arity, weightTable, Assembly.lookup, wd_word, markWidth]
    omega
  · have := T.keys_width _ _ _ _ _ _ _ ht
    omega

variable (P Δ d)

private theorem raise {n k K : ℕ} (hn : 2 ≤ n) (hk : k ≤ K) : n ^ k ≤ n ^ K :=
  Nat.pow_le_pow_right (by omega) hk

theorem rule_of_bounds (hΔ : 3 ≤ Δ)
    (hwidth : Case.Short (fun i : Case F P.b d => arity P i.S i.T i.v i.h.vpos Δ i.R i.r))
    (hsize : Case.Cost (fun i : Case F P.b d => totalCost P i.S i.T i.v i.h.vpos Δ i.R i.r)) :
    ∃ d' K, 0 < K ∧ Phase F Δ (Δ ^ degreePower) d d' P.b K P.ratio 1 := by
  obtain ⟨j₁, h₁⟩ := (added_bound P Δ d).bound
  obtain ⟨j₂, h₂⟩ := (spans_bound P Δ d).bound
  obtain ⟨j₃, h₃⟩ := (meter_bound P Δ d).bound
  obtain ⟨j₄, h₄⟩ := bits_bound P Δ d
  obtain ⟨j₅, h₅⟩ := hwidth.bound
  obtain ⟨j₆, h₆⟩ := hsize
  let K := 8 + (Δ + 1) * 2 + gain Δ + 2 ^ (k Δ) + (d + 1) + j₁ + j₂ + j₃ + j₄ + j₅ + j₆
  have hk : 0 < 2 ^ (k Δ) := by positivity
  have hk₈ : 8 ≤ K := by unfold K; omega
  refine ⟨maxDegree Δ d, K, by omega, ?_⟩
  intro x y S T R w r u z σ h
  have eq := h.units
  subst u
  let i : Case F P.b d := ⟨x, y, S, T, R, w, r, P.b * z, z, K, σ, h⟩
  have raised {n l : ℕ} (hn : 2 ≤ n) (hl : l ≤ K) : n ^ l ≤ n ^ K := raise hn hl
  have ht := (h₁ i).trans (raised i.rate_two (by unfold K; omega))
  obtain ⟨gate, hw, he⟩ := controller h hΔ (by unfold K; omega) (by unfold K; omega) ht
    (by unfold K; omega) (by unfold K; omega)
  let U := next P S T z h.vpos Δ R (T.scheme.h - r)
  refine ⟨⟨U.sweep, Nat.sub_add_cancel h.group, Nat.le_add_right .., ?_, child_degree P Δ d i,
    h.core, rfl, ?_, ?_, ?_, tables h Δ gate, ?_, ?_, scale h Δ, totalCost P S T z h.vpos Δ R r, ?_, he⟩⟩
  · change T.scheme.m + (T.scheme.h - (T.scheme.h - r) + 1) ≤ _
    rw [Nat.sub_sub_self h.group]
    omega
  · exact (h₂ i).trans (raised i.base_two (by unfold K; omega))
  · exact (h₃ i).trans (raised i.base_two (by unfold K; omega))
  · exact (h₄ i).trans (Nat.mul_le_mul_left _ (raised i.rate_two (by unfold K; omega)))
  · exact (few h gate).trans (hk₈.trans (Nat.lt_two_pow_self.le.trans (Nat.pow_le_pow_left i.short_two K)))
  · intro g hg
    exact (narrow h gate hw g hg).trans ((h₅ i).trans (raised i.short_two (by unfold K; omega)))
  · exact (h₆ i).trans (Nat.add_le_add
      (Nat.mul_le_mul_left _ (raised i.long_two (by unfold K; omega)))
      (Nat.mul_le_mul_left _ (raised i.short_two (by unfold K; omega))))

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end

/-! unit 4: OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore.Elect -/

/-! # The common template and label capacity for a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore

open Packing Assembly Assembly.History
variable {F : Type} [Field F] [Fintype F] {x y : Wire} {Y l : ℕ} (P : Rotor F Y l)
    (S : Setup F x y) (T : Template F) (u Δ t : ℕ) (R : Budget) (a : ℕ)

def gain := 89 * 2 ^ t
def e := Nat.clog 2 (gain t * R.load)
def c := Nat.clog 2 (2 ^ S.discount * (gain t * R.load) * S.U + 1)

abbrev meter := Template.Meter.bounded (c S t R) 1 (1 / (2 : ℝ) ^ S.discount)
abbrev cap := Reset.overhead T.scheme (e t R) + R.tag * (2 ^ S.discount * (gain t * R.load))
abbrev book := Reset.Book.make T.scheme u (e t R) (cap S T t R) T.order {S.U}
abbrev next := T.reset P Δ (degreeBound S T Δ) a (book S T u t R) (meter S t R)
abbrev added (Y : ℕ) := (Post.headerFmt (Reset.Child.width (degreeBound S T Δ) Y T.full) (e t R)
    (Reset.Book.lenBits {S.U})).width + Reset.overhead T.scheme (e t R)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end


