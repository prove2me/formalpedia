-- Prove2me | Definitions.hex_92.hex_33.Def_SQChunk074kc
-- name    : SQChunk074kc
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:06:47.570725+00:00
-- url     : https://prove2.me/theorems/923374c9-15af-5f9b-af35-675623989712
-- title:
--   SQChunk074kc
-- statement:
--   SQChunk074kc is a chunk of the square-exponent matrix development, importing only the published server modules Def_SQChunk074ma and Def_SQChunk074mb. It sends a short window to every child and group, giving the gathered and queries formats, the volume, collect and distribute constructions, and the window and header networks. $$\\mathrm{windowCost}(N)=100\\cdot\\mathrm{packetCost}+136\\cdot\\mathrm{queries}\\text{ width}$$ The window cost bounds the work of distributing a short window across children. Formalization Note: Definitions-chunk submission; envelope repoints the burned kb predecessor to its published ma+mb split (jobs 7ab96562 and c64338b4 PUBLISHED); body verbatim from keeper 074kc modulo envelope.

import Definitions.hex_4f.hex_5d.Def_SQChunk074ma
import Definitions.hex_36.hex_8e.Def_SQChunk074mb

set_option autoImplicit false

/-! # Sending a short window to every child and group -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)

local notation "a" => D.scheme.h
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d
local notation "W" => Window.Walks n A.scheme.d (row A D.scheme.h k)
local notation "src" => pair A k

abbrev gathered := (src).pair ((Format.vec m (coincides d n)).pair (Fmt.groups m d a W))
abbrev queries := Format.vec D.scheme.m (.vec a (sample A a k n t))
def volume := 2 ^ a * (W).width

def collect (r : (src).obj) : (gathered A D k n).obj :=
  (r, mask A n r.1, Window.reads n (packet A a k ha r))

def distribute (r : (gathered A D k n).obj) : (queries A D k n t).obj :=
  fun v i =>
    let p := Match.rowIndex m t (Fin.cast (congrArg (2^·) hm) v)
    ((A.live r.1.1 p.1, p.2), (r.1.2.1, i), r.2.1 p.1, (r.2.2 p.1).2 i)

def lookupKey (r : (src).obj) : (queries A D k n t).obj :=
  fun v i => look A a k ha n t r (Fin.cast (congrArg (2^·) hm) v) i

def windowCost (N : ℕ) :=
  100 * ((src).width + packetCost A a k + maskCost A n + (gathered A D k n).width) +
    136 * (queries A D k n t).width + (n + 1) * Window.readCost m d (volume A D k n) N

variable [Field F]

private theorem distribute_net :
    Circuit F (gathered A D k n) (queries A D k n t) (distribute A D k n t hm)
      ((gathered A D k n).width + 34 * (queries A D k n t).width) := by
  apply Window.Tile.project_const
  rintro ⟨v, i, j⟩
  let p := Match.rowIndex m t (Fin.cast (congrArg (2^·) hm) v)
  rcases j with (j|j)|(j|j)|j|j
  · exact .inl ⟨.inl (.inl (.inr (p.1, .inl (.inl j)))), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr t).code p.2 j, fun _ => rfl⟩
  · exact .inl ⟨.inl (.inr (.inl j)), fun _ => rfl⟩
  · exact .inr ⟨(Format.addr a).code i j, fun _ => rfl⟩
  · exact .inl ⟨.inr (.inl (p.1, j)), fun _ => rfl⟩
  · exact .inl ⟨.inr (.inr (p.1, .inr (i, j))), fun _ => rfl⟩

theorem window_net {I : Type*} {u N : ℕ} {L : Set (Table F)} (hu : 3 ≤ u)
    (hn : 0 < n) (access : Access F u L (m + d) (volume A D k n) N)
    (x : I → (src).obj)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) :
    Computes F u L src (queries A D k n t) x (lookupKey A D k n t ha hm ∘ x)
      (fun _ => 1) (windowCost A D k n t N) := by
  have send := Computes.of_map (L := L) (x := x) (Map.circuit hu (packet_net A a k ha)) (fun _ => rfl)
  have read := Window.reads_net (r := n) hu access (fun i => packet A a k ha (x i)) hr le_rfl
  have first : Circuit F src A.format Prod.fst ((src).width + 2 * A.format.width) :=
    Circuit.project Sum.inl (fun _ _ => rfl)
  have eqs := Computes.of_map (L := L) (x := x) (Map.circuit hu (first.comp (mask_net A n hn))) (fun _ => rfl)
  have copy := Computes.of_map (L := L) (x := x) (Map.circuit hu (Circuit.id F src)) (fun _ => rfl)
  have all := Computes.pair hu copy (Computes.pair hu eqs (send.comp read))
  have output := Computes.of_map (x := collect A D k n ha ∘ x) (L := L)
    (Map.circuit hu (distribute_net A D k n t hm)) (fun _ => rfl)
  have net := all.comp output
  simp only [one_mul] at net
  refine net.mono ?_
  have hv : A.format.width ≤ (src).width := by rw [Format.width_pair A.format]; omega
  unfold windowCost
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end

/-!
# Selecting a relative header from a short observation

Only one group is needed for each child. The frozen flag is
available separately at the parent. Global addresses never
enter the dictionary gate.
-/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
open scoped Classical

variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "m" => A.scheme.m
local notation "d" => A.scheme.d
local notation "l" => D.scheme.d
local notation "src" => pair A k
local notation "Q" => queries A D k n t

abbrev vertexFormat := Format.pair .bit (sample A D.scheme.h k n t)

def vertexKey (x : (src).obj) (v : B (m + t)) : (vertexFormat A D k n t).obj :=
  (A.frozen x.1 (Match.rowIndex m t v).1, look A D.scheme.h k ha n t x v 0)

abbrev headers := Format.vec (m + t) (Child.Suffix d t l)

def HeaderLocal {I : Type*} (x : I → (src).obj) (z : I → (headers A D t).obj) : Prop :=
  ∀ q q' v v', vertexKey A D k n t ha (x q) v = vertexKey A D k n t ha (x q') v' → z q v = z q' v'

abbrev request := Format.pair (Neighborhood.Rows m d) (.vec (m + t) (vertexFormat A D k n t))

private def take (r : (Format.pair src Q).obj) : (request A D k n t).obj :=
  (A.nav r.1.1, fun v =>
    (A.frozen r.1.1 (Match.rowIndex m t v).1, r.2 (Fin.cast (congrArg (2^·) hm.symm) v) 0))

def headerWidth := (vertexFormat A D k n t).width + (Child.Suffix d t l).width

def headerCost (N : ℕ) := 100 * ((src).width + (Q).width + (request A D k n t).width) +
  windowCost A D k n t N + 2 ^ (m + t) * (1 + headerWidth A D k n t)

variable [Field F]

private theorem take_net :
    Circuit F (.pair src Q) (request A D k n t) (take A D k n t hm)
      ((Format.pair src Q).width + 2 * (request A D k n t).width) := by
  let idx : (request A D k n t).pins → (Format.pair src Q).pins
    | .inl (v, j) => .inl (.inl (.inl (v, .inl j)))
    | .inr (v, .inl j) => .inl (.inl (.inr ((Match.rowIndex m t v).1, .inl (.inr j))))
    | .inr (v, .inr j) => .inr (Fin.cast (congrArg (2^·) hm.symm) v, 0, j)
  exact Circuit.project idx (by rintro x (⟨v, j⟩|⟨v, j|j⟩) <;> rfl)

include hm in
theorem header_net {I : Type*} (x : I → (pair A k).obj) (z : I → (headers A D t).obj)
    (h : HeaderLocal A D k n t ha x z)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = headerWidth A D k n t ∧
      ∀ {u N : ℕ} {L : Set (Table F)}, 3 ≤ u → headerWidth A D k n t ≤ u → gate ∈ L →
      Access F u L (m + d) (volume A D k n) N →
      Computes F u L src (Child.Input m d t l) x (fun i => (A.nav (x i).1, z i))
        (fun _ => 1) (headerCost A D k n t N) := by
  let U := vertexFormat A D k n t
  let V := Child.Suffix d t l
  let gateKey (p : I × B (m + t)) := vertexKey A D k n t ha (x p.1) p.2
  let val (p : I × B (m + t)) := z p.1 p.2
  have hf : Function.FactorsThrough val gateKey := fun _ _ => h _ _ _ _
  let default' : U.obj → V.obj := fun _ => V.code.symm (fun _ => false)
  let f := Function.extend gateKey val default'
  refine ⟨lookup F U V (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, headerWidth, U, V]
  intro u N L hu hw hg access
  have one : Map F u L U V f (1 + headerWidth A D k n t) := by
    rw [headerWidth, ← add_assoc]
    exact Kernel.lookup hw hg
  have first := window_net A D k n t ha hm hu hn access x hr
  have cp := Computes.of_map (x := x) (L := L) (Map.circuit hu (Circuit.id F src)) (fun _ => rfl)
  let y (i : I) : (request A D k n t).obj := (A.nav (x i).1, vertexKey A D k n t ha (x i))
  have prep := (Computes.pair hu cp first).comp (Computes.of_map (y := y)
    (Map.circuit hu (take_net A D k n t hm)) (fun _ => rfl))
  have gate := (Map.circuit hu (Circuit.id F (Neighborhood.Rows m d))).par
    (Map.vec _ (fun _ : B (m + t) => one))
  have fields (i : I) : Prod.map id (fun x v => f (x v)) (y i) = (A.nav (x i).1, z i) :=
    Prod.ext rfl (funext fun v => hf.extend_apply default' (i, v))
  have end' := Computes.of_map (x := y) gate fields
  have net := prep.comp end'
  simp only [one_mul] at net
  refine net.mono ?_
  have hv : (Neighborhood.Rows m d).width ≤ (request A D k n t).width := by
    rw [Format.width_pair]; exact Nat.le_add_right ..
  rw [Format.width_pair src Q, headerCost]
  omega

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end


