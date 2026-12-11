-- Prove2me | Definitions.hex_df.hex_a3.Def_SQChunk074ld
-- name    : SQChunk074ld
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T13:33:14.651969+00:00
-- url     : https://prove2.me/theorems/dfa365eb-de94-5290-a5ae-d35177a6e2a8
-- title:
--   SQChunk074ld
-- statement:
--   SQChunk074ld is the next piece after SQChunk074lc in the square-exponent development (blk2 via 074recut of burned 074ha 4c4ea039 job 20a6d562 ERROR 300s gate-428; NEVER post burned 074ko dda1c47b; NEVER post a0d8eef5 L1-to-burned-ko form), verbatim prestage copy with pred-only envelope sole-importing the published SERVER module Definitions.Def_SQChunk074lc (sole L1 SERVER; PUBLISHED run513 2nd poll, job 39578f18, tid 38910d0d-255d-52aa-aa85-9009221f33a6, server sha 4a8b4fe4 == posted). Gate order ...074kt(PUBLISHED run507)->074la(PUBLISHED run509)->074lb(PUBLISHED run511)->074lc(PUBLISHED run513)->074ld->074le(L1->074ld unchanged)... one step/run. Formalization Note: Definitions-chunk submission; sole predecessor import Def_SQChunk074lc SERVER; FULL guard ZERO incl comments (MetaM/initialize/m!/s!/unsafe/macro/syntax/elab/delab/declare_syntax_cat/infix/prefix/prelude/native_decide/sorry/admit/maxHeartbeats/maxRecDepth/axiom absent; ld carries NO maxHeartbeats line — lc's documented L69 hb line is in lc body only, no waiver invoked for ld); gate513 own olean-deleted rebuild EXIT0 Built Definitions.Def_SQChunk074ld (17s) WALL 23.94s <=120s pinned v4.33.1 shared-cache squareexp sandbox (sandbox file byte-identical to staged prestage, sha asserted; sandbox-clear after 35s in-process wait, cwd-scoped pgrep first), FULL64 recomputed fresh == prestage metadata handoffs/sq074ld-prestage/Def_SQChunk074ld/metadata.json (2745fc0c).

import Definitions.hex_38.hex_91.Def_SQChunk074lc

set_option autoImplicit false

/-! # Printing the next table names and updating their exterior labels -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)
  (s : ∀ q : (frame S T (P.b * z) Δ R).state, Poll h q)
  (hd : 0 < Δ) (hr : (Δ + 1) * 2 ≤ K)

local notation "a" => (T.scheme.h - r)
local notation "hc" => degree_le S T Δ
local notation "hb" => choices P
local notation "M" => book P S T z h.vpos
local notation "𝓒" => cap P S T z h.vpos Δ R
local notation "𝓚" => meter S Δ R
local notation "Y" => next P S T z h.vpos Δ R a
local notation "A" => Mid P S T Δ r
local notation "j" => (T.scheme.m + T.scheme.d)

abbrev Path := Σ q : (frame S T (P.b * z) Δ R).state, (s q).choices

def mid (i : Path h s) : (A).obj :=
  ((ticket h i.1 (s i.1) i.2).head hb, i.1.val.rows.1, i.1.val.trail)

theorem second : ∃ table : Table F, Processor.arity table = issueWidth P S T z h.vpos Δ R r ∧
    ∀ {u : ℕ} {L : Set (Table F)}, 3 ≤ u → table ∈ L → issueWidth P S T z h.vpos Δ R r ≤ u →
    (∀ v, Access F u L j v (accessCost j v)) →
    Assembly.Computes F u L A (S.format Y) (mid h s)
      (fun i => (result h i.1 (s i.1) i.2 hd hr).code) (fun _ => 1)
      (secondCost P S T z h.vpos Δ R r) := by
  let q (i : Path h s) := ticket h i.1 (s i.1) i.2
  let E := T.Headed a (b P) Δ (degreeBound S T Δ)
  let D := Saved S T
  let rm (i : Path h s) := room h i.1 (s i.1) i.2 hd
  obtain ⟨table, hwidth, hgate⟩ := T.trace_net hb hc M 𝓒 𝓚 q rm (fun i => ready h i.1 (s i.1) i.2 hd)
  refine ⟨table, hwidth, ?_⟩
  intro u L hu hm hw acc
  let l := precision S T Δ r
  have hl : T.size a ≤ l := (Nat.le_add_right ..).trans (Nat.le_add_right ..)
  have hh : 2 ^ (Window.Tile.radius T.scheme.d + ((T.scheme.h - a) + 1)) ≤ l :=
    (Nat.le_add_left ..).trans (Nat.le_add_right ..)
  have hq : 2 ^ (T.degree a Δ (degreeBound S T Δ)) ≤ l := Nat.le_add_left ..
  have gate := hgate hu hm hw (acc (walk P T r)) le_rfl hl hh hq
  have left : Circuit F A E Prod.fst ((A).width + 2 * E.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have right : Circuit F A D Prod.snd ((A).width + 2 * D.width) :=
    Circuit.project Sum.inr (fun _ _ => rfl)
  have labels := (Computes.of_map (x := mid h s) (L := L) (Map.circuit hu left) (fun _ => rfl)).comp gate
  have read := Computes.of_map (x := mid h s) (L := L) (Map.circuit hu right) (fun _ => rfl)
  simp only [one_mul] at labels
  let mv (i : Path h s) := move h i.1 (s i.1) i.2 hd
  have hw' := Trail.propagate hu S.d (acc (origin S T)) le_rfl
    (fun i : Path h s => i.1.val.rows.1) (fun i : Path h s => i.1.val.trail)
    mv (T.parent a) (fun i => i.1.val.encodes.reciprocal) (fun _ => rfl) labels read
  refine hw'.mono ?_
  unfold secondCost issueCost
  apply Nat.add_le_add_right
  apply Nat.add_le_add_right
  have he : (A).width = E.width + D.width := Format.width_pair ..
  unfold l
  omega

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end

/-!
# Summing the selector tape in one batch subround

Selectors have a unique representation and an invalid selector has
zero weight. The resulting next state includes the transported
exterior names. The final scalar withdrawal restores neutrality.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
open Packing Assembly Coloring
open scoped Classical

variable {F : Type} [Field F] {x y : Wire} {P : Gadget F}
  {S : Setup F x y} {T : Template F} {z Δ : ℕ} {R : Budget} {w r d K : ℕ} {σ : ℝ}
  (h : Phase.Input S T R w r P.b (P.b * z) z d K σ)

local notation "a" => (T.scheme.h - r)
local notation "B₁" => Phase.after S T r R K P.ratio 1 σ
local notation "Y" => next P S T z h.vpos Δ R a
local notation "X" => frame S T (P.b * z) Δ R
local notation "Z" => T.Candidate a (b P)

def interim (Δ : ℕ) := Snapshot.restrict (fun e : Snapshot.Data S
  (next P S T z h.vpos Δ R (T.scheme.h - r)) z => Ready (Δ ^ degreePower) B₁ e.sweep)

variable (hd : 3 ≤ Δ) (hr : (Δ + 1) * 2 ≤ K) (hg : gain Δ ≤ K)
  (ht : added P S T z h.vpos Δ R (T.scheme.h - r) ≤ (Phase.rate S T r R) ^ K)

private def assign (s : ∀ q : (X).state, Poll h q) : Selected X (interim h Δ) Z where
  choice q := (s q).choices
  index q := (s q).selector (choices P)
  next q i := ⟨result h q (s q) i (by omega) hr, preserved h q (s q) i (by omega) hr hd hg ht⟩
  scalar _ _ := 1
  expands q x y := by
    simp only [one_mul]
    exact (expands h q (s q) (by omega) hr x y).symm

private theorem start_at (s : ∀ q : (X).state, Poll h q) (i : Path h s) :
    start (P := P) (r := r) i.1 (((s i.1).selector (choices P)).write i.2) = mid h s i :=
  Prod.ext ((ticket h i.1 (s i.1) i.2).headed_eq (choices P)) rfl

include hd hr hg ht in
theorem controller (hk : 2 ^ (k Δ) ≤ K) (hq : d + 1 ≤ K) :
    ∃ gate : Table F, Processor.arity gate = issueWidth P S T z h.vpos Δ R r ∧
      Transforms F (scale h Δ) (allowed h Δ gate) X (frame S (Y).sweep z (Δ ^ degreePower) B₁)
        (totalCost P S T z h.vpos Δ R r) := by
  have pos : 0 < Δ := by omega
  let s (q : (X).state) := Classical.choice (elect h q pos hk)
  obtain ⟨gate, hw, hnet⟩ := second h s pos hr
  refine ⟨gate, hw, ?_⟩
  let L := allowed h Δ gate
  have fit := fits (Δ := Δ) h
  unfold arity at fit
  have h₁ := first h gate hk hq s
  have h₂ := hnet (L := L) (three h) (Or.inr (Finset.mem_insert_self ..)) (by omega)
    (fun v => (access h gate hk hq v).1)
  have eqn : mid h s = fun i : Path h s =>
      start (P := P) (r := r) i.1 (((s i.1).selector (choices P)).write i.2) :=
    funext fun i => (start_at h s i).symm
  rw [eqn] at h₂
  let Q := assign h hd hr hg ht s
  have run := Transforms.checked (three h) Q (fun i c _ _ => start (P := P) (r := r) i c)
    (h₁.restrict Prod.fst) (h₂.restrict Prod.fst)
  have hs : Snapshot.sweepTable Y ∈ L := Or.inr (Finset.mem_insert_of_mem (Finset.mem_insert_self ..))
  refine run.comp (Snapshot.sweep (fun _ h => h) (three h) ?_ hs)
  exact (Nat.le_add_left ..).trans fit

end OAI.LinearAlgebra.MatrixExponent.BatchDescent.Beat
end


