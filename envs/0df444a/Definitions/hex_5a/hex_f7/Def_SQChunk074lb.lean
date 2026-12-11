-- Prove2me | Definitions.hex_5a.hex_f7.Def_SQChunk074lb
-- name    : SQChunk074lb
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:25:33.327453+00:00
-- url     : https://prove2.me/theorems/5af7ff21-1060-5031-a77a-dfe530bb1935
-- title:
--   SQChunk074lb
-- statement:
--   SQChunk074lb is the next piece after SQChunk074la in the square-exponent development (blk1 via 074recut of burned 074ha 4c4ea039 job 20a6d562 ERROR 300s gate-428; NEVER post burned 074ko dda1c47b; NEVER post a0d8eef5 L1-to-burned-ko form), verbatim prestage copy with pred-only envelope sole-importing the published SERVER module Definitions.Def_SQChunk074la (sole L1 SERVER; PUBLISHED run509 2nd poll, job f71e338f, tid 69b57e39-6d8e-5763-bb37-0f5a086301e7, server sha 4a7bc9d3 == posted; SERVER name SQChunk074la exactly as in la submit metadata run507). Scoped inventory re-verified gate509: the only hb tokens in lb are the local notation hb (line 19, choices P) and its uses — a notation abbreviation, NOT a hypothesis named hb and NOT a maxHeartbeats waiver; no maxHeartbeats/maxRecDepth line, so no heartbeat waiver is needed or carried. Gate order ...074kt(PUBLISHED run507)->074la(PUBLISHED run509)->074lb... one step/run. Formalization Note: Definitions-chunk submission; sole predecessor import Def_SQChunk074la SERVER; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/axiom absent); gate509 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074lb (4.8s) WALL 7.89s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to staged prestage, sha asserted; sandbox-clear bounded 90s-capped waits: initial attempts notclear vs unrelated 075b/076b/076c/077c leans, cleared 35s on final attempt, cwd-scoped pgrep first), FULL64 recomputed fresh == prestage metadata handoffs/sq074lb-prestage/Def_SQChunk074lb/metadata.json (9e72e322). Per wave6/squareexp sq074lb prestage report verbatim prestage, split rejected (private theorems would be invisible across modules).

import Definitions.hex_69.hex_b5.Def_SQChunk074la

set_option autoImplicit false

/-! # Local load, mass and code budgets for one batch contraction -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)
  (q : (frame S T (P.b * z) Δ R).state) (s : Poll h q) (i : s.choices) (hd : 0 < Δ)

local notation "t" => ticket h q s i
local notation "hc" => degree_le S T Δ
local notation "hb" => choices P
local notation "H" => Template.Branch.layout t hc
local notation "A" => Template.Branch.state t hb
local notation "B₁" => (gain Δ * R.load)
local notation "M" => book P S T z h.vpos

include hd in
theorem estimates :
    (H).Bounded ((4 * Δ) ^ 900) ((4 * degreeBound S T Δ) ^ 900) ((B₁ : ℕ)* (S.z : ℝ)) ∧
    ((H).X : ℝ) ≤ P.ratio * R.width + (S.fringe.Z + σ) ∧
    S.first.Preserves H ∧ ((H).mass : ℝ) ≤ R.mass + 2 * R.width ∧
    S.first.Tracks H (((Δ + 1) * 2) * R.reach) := by
  obtain ⟨bounds, width, preserve, mass, tracks⟩ :=
    (t).estimates hc hd (slack_pos h) (by positivity) q.property.bounded
  refine ⟨⟨bounds.1, bounds.2.1, ?_⟩, ?_, q.val.preserved.trans preserve, ?_,
    q.property.tracks.trans tracks h.height (Nat.sub_le _ _)⟩
  · intro v j
    refine (bounds.2.2 v j).trans ?_
    simp only [gain, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, mul_assoc]
    gcongr; norm_num
  · exact width.trans (add_le_add_left (mul_le_mul_of_nonneg_left q.property.width P.ratio_bounds.1) _)
  · rw [mass, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
    exact add_le_add q.property.mass (mul_le_mul_of_nonneg_left q.property.width (by norm_num))

include hd in
theorem mass : (H).mass ≤ S.cap :=
  Nat.cast_le.mp ((estimates h q s i hd).2.2.2.1.trans h.history)

private theorem widths (j : (t).p.post.toPresentation.BorderSpan) :
    (t).p.post.toPresentation.borderWidth j = S.U :=
  q.val.exterior_width _ j.property.2 j.property.1

include hd in
theorem room : (A).Room (e Δ R) := by
  apply (t).room hb hd (by positivity) q.property.bounded
  · have hh := Nat.le_pow_clog (by decide : 1 < 2) B₁
    have hv : B₁ * S.z ≤ 2 ^ (e Δ R) * z := Nat.mul_le_mul hh (scale_le h)
    unfold gain at hv
    rw [← mul_assoc]
    exact_mod_cast hv
  · intro j
    exact h.ceiling.trans_eq (widths h q s i j).symm

local notation "rm" => room h q s i hd

theorem tagged : (A).Charged (M).ord S.z R.tag := fun v => q.property.tagged v.1 v.2

theorem ready : (t).Ready hb hc M rm (cap P S T z h.vpos Δ R) := by
  refine (t).fitted hb hc hd M rm q.property.neutral ?_ (tagged h q s i) h.zpos
    (mass h q s i hd) (estimates h q s i hd).1.2.2 le_rfl
  intro j
  exact History.Book.represent T.scheme P z h.vpos T.order {S.U}
    (Finset.mem_singleton.mpr (widths h q s i j))

include hd in
theorem valid : (meter S Δ R).Valid H := by
  have hU : S.z ≤ S.U := (scale_le h).trans ((Nat.le_mul_of_pos_left _ P.pos).trans h.ceiling)
  have hn : 2 ^ S.discount * B₁ * S.z < 2 ^ (c S Δ R) :=
    (Nat.mul_le_mul_left _ hU).trans_lt (Nat.lt_of_succ_le (Nat.le_pow_clog (by decide) _))
  have ht : (2 : ℝ) ^ S.discount * ((B₁ : ℕ) * (S.z : ℝ)) < 2 ^ (c S Δ R) := by
    rw [← mul_assoc]
    exact_mod_cast hn
  have scale : (B₁ : ℕ) * (S.z : ℝ) < 1 * (2 : ℝ) ^ (c S Δ R) := by
    rw [one_mul]
    exact (le_mul_of_one_le_left (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2))).trans_lt ht
  exact Template.Meter.valid_of_charge (H) (c S Δ R) _ (mass h q s i hd)
    (estimates h q s i hd).1.2.2 scale ht (fun _ => ⟨1, Nat.cast_one.symm⟩)

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


