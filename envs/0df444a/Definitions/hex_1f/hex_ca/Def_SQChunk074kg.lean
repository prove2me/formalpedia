-- Prove2me | Definitions.hex_1f.hex_ca.Def_SQChunk074kg
-- name    : SQChunk074kg
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:16:03.567963+00:00
-- url     : https://prove2.me/theorems/1fcaa6f6-f935-511c-80ba-f655bd222333
-- title:
--   SQChunk074kg
-- statement:
--   SQChunk074kg is a chunk of the square-exponent matrix development, importing only the published server module Def_SQChunk074kf. It gives a single controlled layout across all branches of a reset. $$\mathrm{select}$$ A selection with controlled layout is constructed for every input branch. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kf (job 928eeb11 PUBLISHED run450); body verbatim from keeper 074kg (envelope audited: kg needs only kf-chain decls, ke/kd/kc/ma/mb transitively via kf); maxHeartbeats absent.

import Definitions.hex_8a.hex_c9.Def_SQChunk074kf

set_option autoImplicit false

/-! # A single controlled layout across all branches of a reset -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
open Packing Coloring
open scoped Classical
variable {F : Type} [Field F] [Fintype F] {A : Template F} {u a Δ D Y w k : ℕ} {W cost : ℝ}
  [NeZero Y] [NeZero w] {I : Type*} (U : I → Setup A.scheme A.scheme.h u a Δ D Y w W)
  (R : Rotor F Y w) (fit : ∀ i, (U i).Fits R cost) (boards : ∀ i, Board A (U i) k)
  {e cap : ℕ} (b : Book A.scheme u e cap) (M : Template.Meter) (ha : a ≤ A.scheme.h)
local notation "E" => (A.reset R Δ D a b M)
local notation "ex" => (Child.extra R Δ (A.scheme.h - a))
local notation "mx" => (A.scheme.m + ex)
local notation "dx" => (Child.width D Y A.full)
local notation "n" => (A.scheme.h - a + 8)

def select (room : ∀ i, (U i).Room R (fit i) (E).scheme) :
    Selection U R fit boards b M ha := by
  let idx i := (U i).index R (fit i) A.full
  let hd i := (U i).desc R (fit i) A.full
  let L i := (U i).arrange R (fit i) b (idx i) (room i)
  have place i := (U i).arrange_placed R (fit i) b (idx i) (room i)
  refine ⟨L, fun i => Child.build _ _ _ _ (A.nav (boards i).tape.1, hd i),
    Child.code R Δ (A.scheme.h - a), place, fun i => (U i).arrange_ranked R (fit i) b (idx i) (room i),
    ?_, fun i => (U i).describes R (fit i) (boards i), hd, ?_, fun _ => rfl⟩
  · intro i j v z σ h v' z' hr loc loc'
    apply h.look.preview.idx_match R (fit i) (fit j) (k := 0) (by omega)
    · rw [station_parts, station_parts]
      exact Board.start v z
    · rw [station_parts, station_parts]
    · rw [station_parts, station_parts]
      exact h.look.widen (by omega) hr
    · rw [station_parts, station_parts]
  · intro i j x y h
    apply Board.vertex_eq M (place i) (place j) (hd i) (hd j) _ _ h
    · intro v z hv hz he
      unfold hd
      rw [desc_vacant _ _ _ _ _ hv, desc_vacant _ _ _ _ _ hz, he]
    · intro v z σ loc p frozen
      change hd i ((U i).host R (fit i) _) = hd j ((U j).host R (fit j) _)
      unfold hd
      refine ((U i).desc_live R (fit i) A.full _).trans (Eq.trans ?_ ((U j).desc_live R (fit j) A.full _).symm)
      apply p.suffix_eq R (fit i) (fit j) (k := 0) (by omega)
      · rw [station_parts, station_parts]
        exact Board.start v z
      · rw [station_parts, station_parts]
      · change (U i).G.frozen (((U i).result R (fit i)).origin _) ↔
          (U j).G.frozen (((U j).result R (fit j)).origin _)
        rw [station_owner, station_owner]
        exact frozen

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Setup
end

/-! # The two local gates that write a reset from summarized inputs -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} [Field F]

private theorem build_net {m d t l j u : ℕ} {L : Set (Table F)} (hm : j = m + t) (hu : 3 ≤ u) :
    Map F u L (Child.Input m d t l) (Child.Graph j l)
      (fun x => cast (congrArg (fun i => (Child.Graph i l).obj) hm.symm) (Child.build m d t l x))
      (4 * Child.buildCost m d t l) := by
  subst j
  exact Map.circuit hu (Child.build_net F m d t l)

variable (A D : Template F) (k n t : ℕ) (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d
local notation "l" => D.scheme.d

theorem writer_net {I : Type*} (x : I → (pair A k).obj) (y : I → (whole A D).obj)
    (z : I → (headers A D t).obj) (fields : Local A D k n t ha hm x y)
    (control : HeaderLocal A D k n t ha x z)
    (build : ∀ i, cast (congrArg (fun v => (Child.Graph v l).obj) hm.symm)
      (Child.build m d t l (A.nav (x i).1, z i)) = header D (y i).1)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ f g : Table F, Processor.arity f = printWidth A D k n t ∧ Processor.arity g = headerWidth A D k n t ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → printWidth A D k n t ≤ u → headerWidth A D k n t ≤ u →
      f ∈ L → g ∈ L → Access F u L (m + d) (volume A D k n) N →
      Computes F u L (pair A k) (whole A D) x y (fun _ => 1)
        (printCost A D k n t N (headerCost A D k n t N + 4 * Child.buildCost m d t l)) := by
  obtain ⟨f, hf, body⟩ := print_net A D k n t ha hm x y fields hr hn
  obtain ⟨g, hg, head⟩ := header_net A D k n t ha hm x z control hr hn
  refine ⟨f, g, hf, hg, ?_⟩
  intro u N L hu hp hq h₁ h₂ access
  have next := (head hu hq h₂ access).comp (Computes.of_map
    (y := fun i => header D (y i).1) (build_net (L:=L) hm hu) build)
  simp only [one_mul] at next
  exact body hu hp h₁ access next

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end


