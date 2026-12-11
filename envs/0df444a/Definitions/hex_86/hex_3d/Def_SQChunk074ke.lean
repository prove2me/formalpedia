-- Prove2me | Definitions.hex_86.hex_3d.Def_SQChunk074ke
-- name    : SQChunk074ke
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:12:10.88156+00:00
-- url     : https://prove2.me/theorems/863d5559-d4a0-54e7-8f63-53d4827d7601
-- title:
--   SQChunk074ke
-- statement:
--   SQChunk074ke is a chunk of the square-exponent matrix development, importing only the published server module Def_SQChunk074kd. It gives the local condition for issuing attachment requests from the reset windows. $$\mathrm{QueryLocal}\;\mathrm{determines}\;\mathrm{tickets}$$ The local condition determines every attachment ticket consistently. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kd (job 49f11212 PUBLISHED run448); body verbatim from keeper 074ke modulo envelope (envelope audited: ke needs only kd-chain decls, kc/ma/mb transitively via kd).

import Definitions.hex_91.hex_93.Def_SQChunk074kd

set_option autoImplicit false

/-! # Issuing attachment requests from the reset windows -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile

open Coloring
open scoped Classical
variable {F : Type} (A D : Template F) (T : Attachment A) (k n t slots : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "U" => sample A D.scheme.h k n t
local notation "V" => Format.pair Format.bit (T.orders D slots 0)
local notation "src" => pair A k
variable {I : Type*} (x : I → (pair A k).obj) (qs : I → Attachment.Query T D slots 0)

def QueryLocal : Prop :=
  ∀ q q' v v' i i',
    lookupKey A D k n t ha hm (x q) v i = lookupKey A D k n t ha hm (x q') v' i' →
    ((qs q).ticketAt v i).2 = ((qs q').ticketAt v' i').2

def queryWidth := (U).width + (V).width
def queryCost (N H : ℕ) :=
  4 * T.format.width + 20 * (src).width + H + windowCost A D k n t N +
    2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + queryWidth A D T k n t slots))

private theorem ticket (h : QueryLocal A D T k n t slots ha hm x qs) :
    ∃ f : (U).obj → (V).obj,
      ∀ q v i, f (lookupKey A D k n t ha hm (x q) v i) = ((qs q).ticketAt v i).2 := by
  have hx (z : (U).obj) : ∃ o : (V).obj,
      ∀ q v i, lookupKey A D k n t ha hm (x q) v i = z → o = ((qs q).ticketAt v i).2 := by
    by_cases hs : ∃ q v i, lookupKey A D k n t ha hm (x q) v i = z
    · obtain ⟨q, v, i, hq⟩ := hs
      exact ⟨_, fun q' v' i' ht => h q q' v v' i i' (hq.trans ht.symm)⟩
    · exact ⟨(V).code.symm (fun _ => false), fun q v i he => (hs ⟨q, v, i, he⟩).elim⟩
  choose f hf using hx
  exact ⟨f, fun q v i => hf _ _ _ _ rfl⟩

/-- The separate dictionary gate emits all local controls. Its input
window and the fresh core use the same reset data. -/
theorem query_net [Field F] (h : QueryLocal A D T k n t slots ha hm x qs)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = queryWidth A D T k n t slots ∧
      ∀ {u N H : ℕ} {L : Set (Table F)}, 3 ≤ u → queryWidth A D T k n t slots ≤ u → gate ∈ L →
      Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Computes F u L src D.format x (fun i => (qs i).fresh) (fun _ => 1) H →
      Computes F u L (T.format.pair src) (T.Requests D slots 0)
        (fun i => ((qs i).old, x i)) (fun i => (qs i).requests) (fun _ => 1)
        (queryCost A D T k n t slots N H) := by
  obtain ⟨f, hf⟩ := ticket A D T k n t slots ha hm x qs h
  refine ⟨lookup F U V (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, queryWidth]
  intro u N H L hu hw hg access fresh
  have one : Map F u L U V f (1 + queryWidth A D T k n t slots) :=
    by rw [queryWidth, ← add_assoc]; exact Kernel.lookup hw hg
  have rows := Map.vec _ (fun _ : B D.scheme.m => Map.vec _ (fun _ : B D.scheme.h => one))
  have data : Computes F u L (queries A D k n t) (.vec D.scheme.m (.vec D.scheme.h V))
      (lookupKey A D k n t ha hm ∘ x) (fun i v j => ((qs i).ticketAt v j).2) (fun _ => 1)
      (2 ^ D.scheme.m * (2 ^ D.scheme.h * (1 + queryWidth A D T k n t slots))) := by
    refine Computes.of_map rows ?_
    intro i; funext v j; exact hf i v j
  have area := window_net A D k n t ha hm hu hn access x hr
  have keep := Computes.of_map (x := fun i => (qs i).old) (L := L) (Map.circuit hu (Circuit.id F T.format))
    (fun _ => rfl)
  have all := keep.par (Computes.pair hu fresh (area.comp data))
  simp only [one_mul] at all
  exact all.mono (by unfold queryCost; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

/-! # One short lookup table computes all reset records -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
open Packing Coloring Setup
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k n : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {U V : Setup A.scheme A.scheme.h u a Δ D Y w W}
  {b : Board A U k} {c : Board A V k}
  {R : Rotor F Y w} {fit : U.Fits R cost} {fit' : V.Fits R cost}
  {e cap t d : ℕ} {B' : Book A.scheme u e cap}
  {L : U.Layout R fit B' (A.scheme.m + t) d} {L' : V.Layout R fit' B' (A.scheme.m + t) d}
  {g g' : (Child.Graph (A.scheme.m + t) d).obj}
  {locate : Coord R A.scheme.h a Δ ↪ B t}
  (M : Template.Meter)
local notation "E" => A.resetTarget B' M (A.scheme.m + t) d a

theorem part_eq (hn : A.scheme.h - a + 8 ≤ n) (hD : 0 < D)
    (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (hp : Placed A L locate) (hq : Placed A L' locate) (ha : Ranked L) (hb : Ranked L')
    (hi : ∀ v z σ, Sample b c v z σ n → IndexAgrees L L' (path v z) σ v z)
    (hu : ∀ t, U.G.diagram.arity t = 0 → ∀ x, Transcript.sample (U.G.diagram.table t) x = 1)
    (hv : ∀ t, V.G.diagram.arity t = 0 → ∀ x, Transcript.sample (V.G.diagram.table t) x = 1)
    (hs : B'.Ready L g.1) (ht : B'.Ready L' g'.1)
    {i j : B (A.scheme.m + t)} {x y : B a}
    (he : Tile.look A a k U.groups n t b.tape i x = Tile.look A a k V.groups n t c.tape j y) :
    Tile.part A E (emitted M L g (parent A t)) i x =
      Tile.part A E (emitted M L' g' (parent A t)) j y := by
  rcases matched hp hq he with ⟨hl, hr⟩|⟨σ, v, z, loc, rfl, rfl, rfl, rfl, h⟩
  · exact (emitted_vacant M L g (parent A t) hl x).trans (emitted_vacant M L' g' (parent A t) hr y).symm
  · exact h.cell hn hD delayed ha hb (hi v z σ h) hu hv loc M hs ht hp.block hq.block (parent A t)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
end


