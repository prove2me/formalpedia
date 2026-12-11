-- Prove2me | Definitions.hex_a3.hex_ae.Def_SQChunk074nb
-- name    : SQChunk074nb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T11:27:20.827373+00:00
-- url     : https://prove2.me/theorems/a3aee73b-1571-5f04-a553-29aa9a513cb1
-- title:
--   SQChunk074nb
-- statement:
--   SQChunk074nb is the second finer recut piece of the burned SQ chunk 074km in the OAI square-exponent matrix development, importing only the published server predecessor Def_SQChunk074na. It carries block 24 verbatim from the keeper body modulo envelope; the companion piece SQChunk074na carries block 23. $$\mathrm{SQChunk074nb}$$ Formalization Note: Definitions-chunk submission; predecessor Def_SQChunk074na PUBLISHED run468 (job d87cfe79, server sha 7c49e1d6); guard scan zero incl comments, maxHeartbeats absent; na+nb bodies byte-exact concat equals burned km body (envelopes stripped); gate468 own olean-deleted rebuild EXIT0 Built 4.4s wall 7s pinned v4.33.1 shared-cache squareexp sandbox. Burned km 5546e2dc (job 238316df ERROR run465) never reposted.

import Definitions.hex_21.hex_53.Def_SQChunk074na

set_option autoImplicit false

/-! # Electing the common layout and matching in an encoded batch -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)

local notation "a" => (T.scheme.h - r)
local notation "C" => degreeBound S T Δ
local notation "cost" => ((R.load : ℝ) * S.z)

include h in
theorem scale_le : S.z ≤ z := Nat.le_of_dvd h.vpos h.divides

include h in
theorem reserve : 0 < S.U := (Nat.mul_pos P.pos h.vpos).trans_le h.ceiling

include h in
theorem slack_pos : 0 ≤ σ :=
  nonneg_of_mul_nonneg_left (le_trans (by positivity) h.slack) (by positivity)

include h in
theorem enough (hK : 2 ^ (k Δ) ≤ K) : k Δ ≤ T.scheme.h - a := by
  rw [Nat.sub_sub_self h.group]
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (hK.trans h.room)

include h in
theorem slack (hK : 2 ^ (k Δ) ≤ K) (v : ℕ) (hv : v ≤ 2 ^ T.scheme.m) :
    (2 : ℝ) ^ (k Δ) * cost * (v * 2 ^ a : ℕ) ≤ σ := by
  apply le_of_mul_le_mul_right _ (show (0 : ℝ) < 2 ^ r by positivity)
  apply le_trans _ h.slack
  push_cast
  rw [mul_assoc, mul_assoc (v : ℝ), ← pow_add, Nat.sub_add_cancel h.group, pow_add]
  gcongr
  · exact_mod_cast hK
  · exact_mod_cast hv

include h in
theorem delayed : T.scheme.h - a ≤ 32 * Nat.clog 2 (2 * C) := by
  have hh : 2 ^ S.h ≤ 2 * C := by
    unfold degreeBound
    have := Nat.two_pow_pos T.scheme.m
    have := Nat.two_pow_pos S.h
    omega
  have ht := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    (hh.trans (Nat.le_pow_clog (by decide : 1 < 2) _))
  have := h.height
  omega

variable (q : (frame S T (P.b * z) Δ R).state)

abbrev Poll := T.Selection a (Nat.sub_le _ _) (b P) (k Δ) cost Δ C q.val.encodes σ
  (Nat.mul_pos P.pos h.vpos)

theorem elect (hd : 0 < Δ) (hk : 2 ^ (k Δ) ≤ K) : Nonempty (Poll h q) := by
  have hv : Fintype.card q.val.G.V ≤ 2 ^ T.scheme.m := by
    simpa using Fintype.card_le_of_injective _ q.val.encodes.post.host.injective
  have hl : 0 < cost := by exact_mod_cast (Nat.mul_pos P.pos h.vpos).trans_le h.load
  exact T.selection a (Nat.sub_le _ _) (b P) (k Δ) cost Δ C q.val.encodes σ _
    hd (hd.trans_le (degree_le S T Δ)) (positive Δ) (enough h hk) hl q.property.bounded
    (bins Δ) (slack h hk _ hv) (fun _ => delayed h)

abbrev Ticket := T.Branch P a (Nat.sub_le _ _) (b P) (k Δ) cost Δ C z σ (Nat.mul_pos P.pos h.vpos)

def ticket (s : Poll h q) (i : s.choices) : Ticket (Δ := Δ) h where
  T := Stack.Outer S.input S.output
  x := S.input
  y := S.output
  L := S.fringe
  G := q.val.G
  r := q.val.rows
  p := q.val.encodes
  s := s
  i := i
  v := ((Classical.choice q.property.live, 0), ⟨0, 0⟩)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


