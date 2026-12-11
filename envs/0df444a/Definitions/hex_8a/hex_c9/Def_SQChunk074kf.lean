-- Prove2me | Definitions.hex_8a.hex_c9.Def_SQChunk074kf
-- name    : SQChunk074kf
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:13:52.163769+00:00
-- url     : https://prove2.me/theorems/8ac9bede-d48d-58e2-b255-08e8a5d037dd
-- title:
--   SQChunk074kf
-- statement:
--   SQChunk074kf is a chunk of the square-exponent matrix development, importing only the published server module Def_SQChunk074ke. It gives locality of the graph header from a single group's sample. $$\mathrm{vertex\_eq}$$ Vertices with the same key coincide under the stated locality hypotheses. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074ke (job 32286bb0 PUBLISHED run449); body verbatim from keeper 074kf (envelope audited: kf needs only ke-chain decls, kd/kc/ma/mb transitively via ke).

import Definitions.hex_86.hex_3d.Def_SQChunk074ke

set_option autoImplicit false

/-! # Locality of the graph header from a single group's sample -/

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
  {locate : Coord R A.scheme.h a Δ ↪ B t}
  (M : Template.Meter)
local notation "E" => A.resetTarget B' M (A.scheme.m + t) d a

theorem vertex_eq (hp : Placed A L locate) (hq : Placed A L' locate)
    (f g : B (A.scheme.m + t) → (Child.Suffix A.scheme.d t d).obj)
    (idle : ∀ i j, i ∉ Set.range L.host → j ∉ Set.range L'.host →
      (Match.rowIndex _ t i).2 = (Match.rowIndex _ t j).2 → f i = g j)
    (active : ∀ v z σ loc, Preview b.read c.read (path v z) n → (U.G.frozen v ↔ V.G.frozen z) →
      f (L.host (U.station R fit σ v loc).2) = g (L'.host (V.station R fit' σ z loc).2))
    {i j : B (A.scheme.m + t)}
    (he : Tile.vertexKey A E k n t U.groups b.tape i = Tile.vertexKey A E k n t V.groups c.tape j) :
    f i = g j := by
  obtain ⟨hf, hl⟩ := Prod.mk.inj he
  change Tile.look A a k U.groups n t b.tape i 0 = Tile.look A a k V.groups n t c.tape j 0 at hl
  rcases matched hp hq hl with ⟨hs, ht⟩ | ⟨σ, v, z, loc, _, _, rfl, rfl, h⟩
  · exact idle _ _ hs ht (congrArg (fun x => x.1.2) hl)
  apply active v z σ loc h.look.preview
  rw [← b.frozen, ← c.frozen]
  simp only [hp.host, hq.host, Equiv.apply_symm_apply] at hf
  rw [hf]

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Board
end

/-! # Choosing a layout and common header for each input branch -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {I : Type*} (U : I → Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : ∀ i, (U i).Fits R cost) (boards : ∀ i, Board A (U i) k)
  {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter) (ha : a ≤ A.scheme.h)
local notation "E" => (A.reset R Δ D a b M)
local notation "t" => (Child.extra R Δ (A.scheme.h - a))
local notation "mx" => (A.scheme.m + t)
local notation "dx" => (Child.width D Y A.full)
local notation "n" => (A.scheme.h - a + 8)

structure Selection where
  layout : ∀ i, (U i).Layout R (fit i) b mx dx
  graph : I → (Child.Graph mx dx).obj
  address : Coord R A.scheme.h a Δ ↪ B t
  placed : ∀ i, Placed A (layout i) address
  ranked : ∀ i, Ranked (layout i)
  agree : ∀ i j v z σ, Board.Sample (boards i) (boards j) v z σ n →
    IndexAgrees (layout i) (layout j) (Board.path v z) σ v z
  describes : ∀ i, Child.Describes (m := mx) (d := dx) A.full
    ((U i).graph R (fit i)) (layout i).host (layout i).index (graph i)
  headers : I → (Tile.headers A E t).obj
  control : Tile.HeaderLocal A E k n t ha (fun i => (boards i).tape) headers
  build : ∀ i, Child.build A.scheme.m A.scheme.d t dx (A.nav (boards i).tape.1, headers i) = graph i

namespace Selection
variable {U R fit boards b M ha} (s : Selection U R fit boards b M ha)

abbrev output (i : I) : (Tile.whole A E).obj :=
  emitted M (s.layout i) (s.graph i) (parent A t)

theorem fields (hD : 0 < D) (delayed : A.full = false → A.scheme.h - a ≤ 32 * Nat.clog 2 (2 * D))
    (neutral : ∀ i v, (U i).G.diagram.arity v = 0 → ∀ x, Transcript.sample ((U i).G.diagram.table v) x = 1)
    (ready : ∀ i, b.Ready (s.layout i) (s.graph i).1) :
    Tile.Local A E k n t ha rfl (fun i => (boards i).tape) s.output := by
  intro i j _ _ _ _ eq
  exact Board.part_eq M le_rfl hD delayed (s.placed i) (s.placed j) (s.ranked i) (s.ranked j)
    (s.agree i j) (neutral i) (neutral j) (ready i) (ready j) eq

end Selection
end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end


