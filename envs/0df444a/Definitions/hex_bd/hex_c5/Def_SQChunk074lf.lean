-- Prove2me | Definitions.hex_bd.hex_c5.Def_SQChunk074lf
-- name    : SQChunk074lf
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:48:20.800743+00:00
-- url     : https://prove2.me/theorems/bdc5b4ed-538a-5580-9514-495092e48839
-- title:
--   SQChunk074lf
-- statement:
--   SQChunk074lf is the next block chunk after SQChunk074le in the square-exponent development (chain la->lb->lc->ld->le->lf). Its sole first import is the published SERVER module Definitions.Def_SQChunk074le (PUBLISHED run516 1st poll, job 04cbd60e-e810-4383-9ded-cda7bd7a09e2, theorem_id e11e51d0-754a-5f6b-b6a0-c07de3c85493, server sha e2edba7f == posted). Bytes verbatim from prestage keeper; hb-free, no waiver this turn (lf carries no maxHeartbeats line; lc waiver was lc-body only; 076b/c/d+077c downstream UNNECESSARY/drop-on-restage note stands, 078d/081a/097a UNPROVEN record-or-HOLD). Formalization Note: Definitions-chunk submission; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth absent); gate516 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074lf WALL <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox byte-identical, sha asserted; sandbox-clear bounded, cwd-scoped pgrep first), FULL64 recomputed fresh == metadata handoffs/sq074lf-prestage/Def_SQChunk074lf/metadata.json (aae82929).

import Definitions.hex_e1.hex_1e.Def_SQChunk074le

set_option autoImplicit false

/-! # Electing a valid reset uniformly over a batch -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
open Packing Assembly
open scoped Classical

def tolerance (Δ Y : ℕ) : ℝ := 1 / ((Detour.steps (terminalWidth Δ Y) : ℝ) + 1)

structure Slice (Δ Y l t : ℕ) : Prop where
  enough : 4 * coreBins Δ ≤ Y
  space : Y ^ 2 * l ≤ 2 ^ t
  small : 144 * resetWeight t / (2 : ℝ) ^ t + 4 * (Template.Encodes.margin Δ : ℝ) ^ 2 / (2 : ℝ) ^ t ≤ tolerance Δ Y
  core : 3 ≤ Δ

theorem exists_slice (Δ Y l : ℕ) (he : 4 * coreBins Δ ≤ Y) (hd : 3 ≤ Δ) : ∃ t, Slice Δ Y l t := by
  obtain ⟨t, ht, hs⟩ := small_resetWeight (Template.Encodes.margin Δ) (tolerance Δ Y)
    (by unfold tolerance; positivity) (Nat.clog 2 (Y ^ 2 * l))
  exact ⟨t, he, (Nat.clog_le_iff_le_pow (by decide)).mp ht, hs, hd⟩

variable {F : Type} [Field F] {x y : Wire}

def indices (S : Setup F x y) (r : ℕ) (R : Budget) (Δ : ℕ) :=
  Phase.base S r R + 4 * (Template.Encodes.margin Δ) ^ 2

variable {S : Setup F x y} {T : Template F} {R : Budget}
  {w r u d K Δ Y l t : ℕ} {σ : ℝ} (h : Phase.Input S T R w r 1 u u d K σ)
  (s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state)

local notation "a" => (T.scheme.h - r)
local notation "D" => degreeBound S T Δ
local notation "W" => ((2 : ℝ) ^ t * (R.load * S.z : ℕ))
local notation "g" => Template.Encodes.margin Δ
local notation "b" => indices S r R Δ

include h in
omit [Field F] in
private theorem capacity : 0 < W := by
  have := h.vpos.trans_le h.load
  positivity

include h in
omit [Field F] in
private theorem normalized (v : ℝ) (hv : v ≤ (R.load * S.z : ℕ)) : v / W ≤ 1 / (2 : ℝ) ^ t := by
  rw [div_le_div_iff₀ (capacity h) (by positivity), one_mul, mul_comm v]
  exact mul_le_mul_of_nonneg_left hv (by positivity)

include h in
omit [Field F] in
theorem unit (_s : Slice Δ Y l t) : (u : ℝ) / W ≤ 1 / (2 : ℝ) ^ t := normalized h u (Nat.cast_le.mpr h.load)

include h in
theorem slack (_s : Slice Δ Y l t) (hk : 2 ^ t ≤ K) (q : (frame S T u Δ R).state) : W * (Fintype.card q.val.G.V * 2 ^ a : ℕ) ≤ σ := by
  have hv : Fintype.card q.val.G.V ≤ 2 ^ T.scheme.m := by
    simpa using Fintype.card_le_of_injective _ q.val.encodes.post.host.injective
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ r by positivity)
  apply le_trans _ h.slack
  push_cast
  rw [mul_assoc, mul_assoc (Fintype.card q.val.G.V : ℝ), ← pow_add, Nat.sub_add_cancel h.group, pow_add]
  gcongr
  · exact_mod_cast hk
  · exact_mod_cast hv

include h in
omit [Field F] in
private theorem limits :
    4 * g ^ 2 < 2 ^ b ∧ 6 * 2 ^ T.scheme.h < 2 ^ b ∧ R.load * S.z * 2 ^ S.discount < 2 ^ b := by
  have hbase : 3 + S.h + Nat.clog 2 (1 + S.U) + S.discount + R.load ≤ b := by
    unfold indices Phase.base
    have := Nat.two_pow_pos r
    have := Nat.lt_two_pow_self (n := S.discount)
    omega
  refine ⟨(Nat.le_add_left ..).trans_lt (Nat.lt_two_pow_self (n := b)), ?_, ?_⟩
  · calc
      _ < 2 ^ 3 * 2 ^ T.scheme.h := Nat.mul_lt_mul_of_pos_right (by decide) (by positivity)
      _ = 2 ^ (3 + T.scheme.h) := (pow_add ..).symm
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by have := h.height; omega)
  · have hz := (Nat.le_of_dvd h.vpos h.divides).trans h.ceiling
    have hz' : S.z ≤ 2 ^ Nat.clog 2 (1 + S.U) :=
      (hz.trans (Nat.le_add_left ..)).trans (Nat.le_pow_clog (by decide) _)
    calc
      _ < 2 ^ R.load * S.z * 2 ^ S.discount := by gcongr; exact h.zpos; exact Nat.lt_two_pow_self
      _ ≤ 2 ^ R.load * 2 ^ Nat.clog 2 (1 + S.U) * 2 ^ S.discount := by gcongr
      _ = 2 ^ (R.load + Nat.clog 2 (1 + S.U) + S.discount) := by rw [pow_add, pow_add]
      _ ≤ _ := Nat.pow_le_pow_right (by decide) (by omega)

include h in
private theorem integer (v : q.val.G.V) (i : Cell T.scheme.h) :
    ∃ n : Coloring.B b, q.val.G.load v i * (2 ^ S.discount : ℕ) = n.val := by
  let G := q.val.G
  let c := (v, i)
  have hm : G.mass ≤ S.fringe.cap := by
    have hp := q.property.mass
    have := h.width
    exact_mod_cast (show (G.mass : ℝ) ≤ S.cap by linarith only [hp, h.history, this])
  let z := ∑ j, if G.park j = c then 1 else 0
  have hp : push G.park S.fringe.charge c = (z : ℝ) := by
    simp only [z, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero, push]
    rfl
  let n := (G.tetherLoad c + degree G.pair c * u + z) * 2 ^ S.discount + G.past c
  have he : G.load v i * (2 ^ S.discount : ℕ) = (n : ℝ) := by
    rw [HostNet.load, hp, HostNet.rate, if_pos hm]
    change (_ + 1 * (z : ℝ) + (1 / (2 : ℝ) ^ S.discount) * G.past c) * _ = _
    simp only [n, c, Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, one_mul]
    field_simp
  have hn : n ≤ R.load * S.z * 2 ^ S.discount := by
    apply (Nat.cast_le (α := ℝ)).mp
    rw [← he, Nat.cast_mul, Nat.cast_mul]
    exact mul_le_mul_of_nonneg_right (q.property.bounded.2.2 v i) (Nat.cast_nonneg _)
  exact ⟨⟨n, hn.trans_lt (limits h).2.2⟩, he⟩

include h s hk in
theorem ok : Template.Encodes.Fits (G := q.val.G) a t Δ D g (2 ^ S.discount)
    (Nat.clog 2 (T.scheme.h + 1)) b W (tolerance Δ Y) where
  corePos := by have := s.core; omega
  full := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  late _ := by
    have he : 2 ^ S.h ≤ 2 * D := by
      unfold degreeBound
      have := Nat.two_pow_pos T.scheme.m
      have := Nat.two_pow_pos S.h
      omega
    have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
      (he.trans (Nat.le_pow_clog (by decide) _))
    have := h.height
    omega
  gap := by
    have := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hk.trans h.room)
    have := h.group
    omega
  depth := Nat.le_pow_clog (by decide : 1 < 2) _
  integer := integer h q
  denominator := Nat.two_pow_pos _
  width := h.vpos
  margin := by unfold Template.Encodes.margin; have := s.core; positivity
  widthLimit := (limits h).1
  weightLimit := (limits h).2.1
  capacity := capacity h
  bound v i := normalized h _ (by rw [Nat.cast_mul]; exact q.property.bounded.2.2 v i)
  cdeg := q.property.bounded.1
  ndeg := q.property.bounded.2.1
  small := s.small

abbrev poll := q.val.encodes.elected (ok h s hk q) s.enough s.space (unit h s)

theorem fits (P : Rotor F Y l) {c : ℝ} (hc : 1 ≤ c) (cost : (Fintype.card P.E : ℝ) ≤ c * Y * l) :
    (poll h s hk q).Fits P c where
  upper := (ok h s hk q).full
  full := q.property.bounded.2.1
  nonneg := zero_le_one.trans hc
  cost := cost
  small := by
    change (Detour.steps (terminalWidth Δ Y) : ℝ) * tolerance Δ Y ≤ 1
    unfold tolerance
    rw [mul_one_div, div_le_one (by positivity)]
    exact le_add_of_nonneg_right zero_le_one

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Restore
end


