-- Prove2me | Definitions.hex_91.hex_93.Def_SQChunk074kd
-- name    : SQChunk074kd
-- status  : Definition
-- author  : @Max Petersen
-- created : 2026-12-11T10:08:39.37466+00:00
-- url     : https://prove2.me/theorems/91939f0f-96f8-53bc-b532-5e8bb4892fcf
-- title:
--   SQChunk074kd
-- statement:
--   SQChunk074kd is a chunk of the square-exponent matrix development, importing only the published server module Def_SQChunk074kc. It gives one dictionary gate shared by all reset decisions in the tile assembly history. $$\mathrm{Local}\;\mathrm{decides}\;\mathrm{reset}$$ The local condition determines every reset decision consistently. Formalization Note: Definitions-chunk submission; sole predecessor import is the published SERVER module Def_SQChunk074kc (job 8db82bae PUBLISHED run447); body verbatim from keeper 074kd modulo envelope (envelope audited: kd needs only kc-chain decls, ma+mb transitively via kc).

import Definitions.hex_92.hex_33.Def_SQChunk074kc

set_option autoImplicit false

/-! # One dictionary gate shared by all reset decisions -/

noncomputable section
namespace OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
open Coloring
open scoped Classical
variable {F : Type} (A D : Template F) (k n t : ℕ)
    (ha : D.scheme.h ≤ A.scheme.h) (hm : D.scheme.m = A.scheme.m + t)
local notation "a" => D.scheme.h
local notation "m" => D.scheme.m
local notation "U" => sample A D.scheme.h k n t
local notation "V" => output A D
local notation "src" => pair A k
variable {I : Type*} (x : I → (pair A k).obj) (y : I → (whole A D).obj)

def Local : Prop :=
  ∀ q q' v v' i i',
    lookupKey A D k n t ha hm (x q) v i = lookupKey A D k n t ha hm (x q') v' i' →
    part A D (y q) v i = part A D (y q') v' i'

def printWidth := (U).width + (V).width
def printCost (N H : ℕ) := 20 * (src).width + H + windowCost A D k n t N +
  2 ^ m * (2 ^ a * (1 + printWidth A D k n t)) + 4 * assembleCost A D

private theorem depends (h : Local A D k n t ha hm x y) :
    ∃ f : (U).obj → (V).obj, ∀ q v i, f (lookupKey A D k n t ha hm (x q) v i) = part A D (y q) v i := by
  have hx (z : (U).obj) : ∃ o : (V).obj,
      ∀ q v i, lookupKey A D k n t ha hm (x q) v i = z → o = part A D (y q) v i := by
    by_cases hs : ∃ q v i, lookupKey A D k n t ha hm (x q) v i = z
    · obtain ⟨q, v, i, hq⟩ := hs
      exact ⟨part A D (y q) v i, fun q' v' i' ht => h _ _ _ _ _ _ (hq.trans ht.symm)⟩
    · exact ⟨(V).code.symm (fun _ => false), fun q v i he => (hs ⟨q, v, i, he⟩).elim⟩
  choose f hf using hx
  exact ⟨f, fun q v i => hf _ _ _ _ rfl⟩

theorem print_net [Field F] (h : Local A D k n t ha hm x y)
    (hr : ∀ i, Fmt.Reciprocal (.vec A.scheme.h (.addr A.scheme.ℓ)) (x i).1.1) (hn : 0 < n) :
    ∃ gate : Table F, Processor.arity gate = printWidth A D k n t ∧
      ∀ {u N H : ℕ} {L : Set (Table F)}, 3 ≤ u → printWidth A D k n t ≤ u → gate ∈ L →
      Access F u L (A.scheme.m + A.scheme.d) (volume A D k n) N →
      Computes F u L src (graph D) x (fun i => header D (y i).1) (fun _ => 1) H →
      Computes F u L src (whole A D) x y (fun _ => 1) (printCost A D k n t N H) := by
  obtain ⟨f, hf⟩ := depends A D k n t ha hm x y h
  refine ⟨lookup F U V (fun x y => @ite F (f x = y) (Classical.propDecidable _) 1 0), ?_, ?_⟩
  · simp only [Processor.arity, lookup, wd_word, printWidth]
  intro u N H L hu hw hg access heads
  have one : Map F u L U V f (1 + printWidth A D k n t) :=
    by rw [printWidth, ← add_assoc]; exact Kernel.lookup hw hg
  have rows := Map.vec _ (fun _ : B m => Map.vec _ (fun _ : B a => one))
  have fields : Computes F u L (queries A D k n t) (body A D) (lookupKey A D k n t ha hm ∘ x)
      (fun i => part A D (y i)) (fun _ => 1) (2 ^ m * (2 ^ a * (1 + printWidth A D k n t))) := by
    refine Computes.of_map rows ?_
    intro q; funext v i; exact hf q v i
  have area := window_net A D k n t ha hm hu hn access x hr
  have all := Computes.pair hu heads (area.comp fields)
  have net := all.comp (Computes.of_map (y := y) (Map.circuit hu (assemble_net A D))
    (fun i => assemble_part A D (y i)))
  simp only [one_mul] at net
  exact net.mono (by unfold printCost; omega)

end OAI.LinearAlgebra.MatrixExponent.Assembly.History.Reset.Tile
end


