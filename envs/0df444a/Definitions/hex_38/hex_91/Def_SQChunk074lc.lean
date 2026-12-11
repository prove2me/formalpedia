-- Prove2me | Definitions.hex_38.hex_91.Def_SQChunk074lc
-- name    : SQChunk074lc
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:29:25.003341+00:00
-- url     : https://prove2.me/theorems/38910d0d-255d-52aa-aa85-9009221f33a6
-- title:
--   SQChunk074lc
-- statement:
--   SQChunk074lc is the next piece after SQChunk074lb in the square-exponent development (blk2 via 074recut of burned 074ha 4c4ea039 job 20a6d562 ERROR 300s gate-428; NEVER post burned 074ko dda1c47b; NEVER post a0d8eef5 L1-to-burned-ko form), verbatim prestage copy with pred-only envelope sole-importing the published SERVER module Definitions.Def_SQChunk074lb (sole L1 SERVER; PUBLISHED run511 2nd poll, job ebfd6332, tid 5af7ff21-1060-5031-a77a-dfe530bb1935, server sha 9e72e322 == posted). WAIVER: SQChunk074lc keeps pre-existing body-intrinsic L69 `set_option maxHeartbeats 600000 in` on `preserved` byte-identical (sha 4a8b4fe4…1d6); removal-first sandbox trial EXIT1 deterministic whnf timeout at default 200000 hb (17.4s), verbatim EXIT0 — waiver necessary, do not strip/alter/raise. Gate order ...074kt(PUBLISHED run507)->074la(PUBLISHED run509)->074lb(PUBLISHED run511)->074lc->074ld(L1->074lc unchanged)... one step/run. Formalization Note: Definitions-chunk submission; sole predecessor import Def_SQChunk074lb SERVER; FULL guard ZERO incl comments EXCEPT documented L69 hb line only (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxRecDepth/axiom absent; maxHeartbeats count exactly 1 = L69); gate511 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074lc (28s) WALL 32.19s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to staged prestage, sha asserted; prerequisite 074lb olean rebuilt EXIT0 8.67s first since sandbox lb olean was missing, then own lc olean-deleted; sandbox-clear 0s cwd-scoped pgrep first), FULL64 recomputed fresh == prestage metadata handoffs/sq074lc-prestage/Def_SQChunk074lc/metadata.json (4a8b4fe4). Per wave6/squareexp sq074lc prestage report verbatim prestage, split rejected (024-26s hot piece, split does not materially lower).

import Definitions.hex_5a.hex_f7.Def_SQChunk074lb

set_option autoImplicit false

/-! # The selected contraction, including exterior stack names -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Assembly
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)
  (q : (frame S T (P.b * z) Δ R).state) (s : Poll h q) (i : s.choices) (hd : 0 < Δ)

local notation "a" => (T.scheme.h - r)
local notation "t" => ticket h q s i
local notation "hc" => degree_le S T Δ
local notation "hb" => choices P
local notation "H" => Template.Branch.layout t hc
local notation "M" => book P S T z h.vpos
local notation "𝓒" => cap P S T z h.vpos Δ R
local notation "𝓚" => meter S Δ R
local notation "rm" => room h q s i hd
local notation "Y" => next P S T z h.vpos Δ R a

abbrev emitted := (t).encodes hb hc M rm 𝓒 𝓚 hd (ready h q s i hd) (valid h q s i hd)
abbrev move := (t).move hb hc M rm 𝓒

def result (hr : (Δ + 1) * 2 ≤ K) : Snapshot.Data S Y z where
  rows := (t).output hb hc M rm 𝓒 𝓚
  G := H
  encodes := emitted h q s i hd
  trail := (move h q s i hd).update S.d q.val.trail
  tracks := by
    have env := estimates h q s i hd
    have slots : 0 < S.d := by
      have hh : 0 < K := by omega
      exact (Nat.mul_pos (by norm_num) (Nat.mul_pos hh h.reach)).trans_le h.origins
    refine q.val.tracks.update ((t).move_agrees hb hc M rm 𝓒 (ready h q s i hd)) (reserve h) slots ?_
    intro v
    exact (S.origins H (emitted h q s i hd).post env.2.2.1
      (env.2.2.2.2.mono (Nat.mul_le_mul_right _ hr)) (reserve h) h.trivalent v).trans h.origins
  preserved := (estimates h q s i hd).2.2.1

variable (hr : (Δ + 1) * 2 ≤ K)

theorem tagged_result : (result h q s i hd hr).Tagged (R.tag + added P S T z h.vpos Δ R a) := by
  intro v j hv
  rw [added, ← add_assoc]
  exact (t).charged_after hb hc M rm (ready h q s i hd) 𝓚
    (tagged h q s i) h.zpos (scale_le h) (v, j) hv

include hd hr in
theorem expands (u : Val S.input) (v : Val S.output) :
    ∑ i, (result h q s i hd hr).G.diagram.eval u v = q.val.G.diagram.eval u v :=
  s.group.eval_contract s.matching P (q.val.G.regroup a (Nat.sub_le _ _)).units h.vpos u v

private theorem core_growth (hΔ : 3 ≤ Δ) : (4 * Δ) ^ 900 ≤ Δ ^ degreePower := by
  have hs : 4 ≤ Δ ^ 2 := by nlinarith
  have grow (n : ℕ) : (4 * Δ) ^ n ≤ Δ ^ (3 * n) := by
    rw [pow_mul]
    exact Nat.pow_le_pow_left ((Nat.mul_le_mul_right Δ hs).trans_eq (pow_succ _ _).symm) _
  have h := grow 900
  rw [show 3 * (900 : ℕ) = degreePower from rfl] at h
  exact h

set_option maxHeartbeats 600000 in
theorem preserved (hΔ : 3 ≤ Δ) (hg : gain Δ ≤ K)
    (ht : added P S T z h.vpos Δ R a ≤ (Phase.rate S T r R) ^ K) :
    Ready (Δ ^ degreePower) (Phase.after S T r R K P.ratio 1 σ) (result h q s i hd hr).sweep := by
  obtain ⟨bounds, width, _, mass, tracks⟩ := estimates h q s i hd
  let E := result h q s i hd hr
  refine ⟨⟨((t).v.1.1, (t).v.2)⟩, E.sweep_neutral, ?_, ⟨?_, ?_, ?_⟩,
    tracks.mono (Nat.mul_le_mul_right R.reach hr), ?_, mass⟩
  · apply (E.sweep_tagged _).mpr
    intro v j hv
    refine ((tagged_result h q s i hd hr) v j hv).trans ?_
    exact Nat.mul_le_mul_right _ (Nat.add_le_add_left ht _)
  · exact fun j => (bounds.1 j).trans (core_growth hΔ)
  · intro j
    have he : Fintype.card E.sweep.G.V ≤ 2 ^ (Y).scheme.m := by
      simpa using Fintype.card_le_of_injective _ E.sweep.encodes.post.host.injective
    exact (Finset.card_le_univ _).trans (he.trans (Nat.le_add_left _ _))
  · intro v j
    change (H).load v j ≤ (K * R.load : ℕ) * (S.z : ℝ)
    exact (bounds.2.2 v j).trans (mul_le_mul_of_nonneg_right
      (Nat.cast_le.mpr (Nat.mul_le_mul_right _ hg)) (Nat.cast_nonneg _))
  · change ((H).X : ℝ) ≤ P.ratio * R.width + 1 * (S.fringe.Z + σ)
    rw [one_mul]
    exact width

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


