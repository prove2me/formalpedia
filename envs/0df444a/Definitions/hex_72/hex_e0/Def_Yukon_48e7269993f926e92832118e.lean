-- Prove2me | Definitions.hex_72.hex_e0.Def_Yukon_48e7269993f926e92832118e
-- name    : Yukon_48e7269993f926e92832118e
-- status  : Definition
-- author  : @yukon
-- created : 2026-09-30T18:27:06.774661+00:00
-- url     : https://prove2.me/theorems/72e0cda0-3336-4616-8a17-6695c8abd6b8
-- title:
--   YukonModule.PolyFun.Interaction.Basic.StrategyOver.part0
-- statement:
--   Source module PolyFun.Interaction.Basic.StrategyOver.
-- source:
--   https://github.com/Verified-zkEVM/PolyFun/blob/dd77aa91dd425ebaec4388270f3a8e3dc7ace571/PolyFun/Interaction/Basic/StrategyOver.lean
--
--   yukon-proof-operation:603a549e4b808808afb94feb8840269effb1b38eada044d269c230f063717899
--   [yukon-proof-receipt:eyJlbnZpcm9ubWVudCI6eyJtYXRobGliUmV2IjoiMGRmNDQ0YTM2MGVhYTYwYWI4YzExZGNhNTFhODZhZjY5Mjk1NTQ3NCIsInRvb2xjaGFpbiI6ImxlYW5wcm92ZXIvbGVhbjQ6djQuMzMuMSJ9LCJoYXNoIjoiMTdiZTc3YjI1ODg5N2NmYWM4MTAxZGU4ZjMwZGRjY2QwY2Y2MmYzNDMyZjBhMGVjYmZhOTM4YzVkNmRjNmU5YiIsImtpbmQiOiJkZWZpbml0aW9uIiwibWFya2VyIjoieXVrb24tcHJvb2Ytb3BlcmF0aW9uOjYwM2E1NDllNGI4MDg4MDhhZmI5NGZlYjg4NDAyNjllZmZiMWIzOGVhZGEwNDRkMjY5YzIzMGYwNjM3MTc4OTkiLCJ0YWciOiJiZXR0ZXItY29kZXMiLCJ0YXJnZXQiOiJZdWtvbl80OGU3MjY5OTkzZjkyNmU5MjgzMjExOGUiLCJ2IjoyfQ]

/-
Copyright (c) 2026 PolyFun Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Quang Dao
-/

module

import all Definitions.hex_42.hex_ce.Def_Yukon_7783576a1d6d80e781ee6951

public import Definitions.hex_fb.hex_f0.Def_Yukon_412e5b809148ac542f47bc32

public import Definitions.hex_42.hex_ce.Def_Yukon_7783576a1d6d80e781ee6951



public import Batteries.Tactic.Lint
public import Mathlib.Data.PFunctor.Univariate.Basic
public import Mathlib.Tactic.Common
public import Mathlib.Init
public import Lean.Message
public import Batteries.Tactic.Lint.Basic
public import Init
public import Mathlib.Data.PFunctor.Multivariate.Basic
public import Mathlib.CategoryTheory.Monad.Types
public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Monad
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.Logic.Equiv.Defs
meta import Definitions.hex_fb.hex_f0.Def_Yukon_412e5b809148ac542f47bc32
meta import Definitions.hex_42.hex_ce.Def_Yukon_7783576a1d6d80e781ee6951
set_option backward.isDefEq.respectTransparency.types false
/-!
# Whole-tree strategies over interaction syntax

This file turns local syntax into whole-tree strategy families. It sits after
`SyntaxOver` and `ShapeOver`: syntax describes one node, shape adds local
continuation reindexing, and `StrategyOver` recursively interprets that syntax
over an entire `FreeM` tree.
-/

public section

universe u a vΓ vΔ w uA uB uA₂ uB₂ t

namespace Interaction

open PFunctor
open PFunctor.FreeM.Displayed (Decoration)

variable {P : PFunctor.{uA, uB}} {Q : PFunctor.{uA₂, uB₂}}
variable {α : Type t}

variable {Agent : Type a} {Γ : P.A → Type vΓ}

/--
Whole-tree local strategy induced by lens-indexed local syntax.

At leaves it returns the output family. At a control node it presents the local
node object supplied by `syn`, whose continuation family is recursively the
strategy for the abstract branch selected by the lens.
-/
@[expose]
def StrategyOver {l : PFunctor.Lens P Q}
    (syn : SyntaxOver l Agent Γ) :
    (agent : Agent) →
    (spec : PFunctor.FreeM P α) →
    Decoration Γ spec →
    (PFunctor.FreeM.PathAlong l spec → Type w) →
    Type w
  | _, .pure _, _, Out => Out ⟨⟩
  | agent, .liftBind pos rest, ⟨γ, ctxs⟩, Out =>
      syn.Node agent pos γ (fun d =>
        StrategyOver syn agent (rest (l.toFunB pos d)) (ctxs (l.toFunB pos d))
          (fun path => Out ⟨d, path⟩))

namespace StrategyOver

variable {Agent₁ : Type a} {Agent₂ : Type u}
variable {l : PFunctor.Lens P Q}

/--
A local homomorphism between two lens-executed `StrategyOver` fibers.

The source and target may use different local syntax objects and different
agents, while sharing the same control lens and node-context decoration.
At each node, `mapNode` translates the source node object into the target node
object after recursive continuations have already been translated.
-/
structure Hom
    (syn₁ : SyntaxOver l Agent₁ Γ) (agent₁ : Agent₁)
    (syn₂ : SyntaxOver l Agent₂ Γ) (agent₂ : Agent₂) where
  /-- Translate a source node object into the target node object at a fixed
  context value, given a map of the already-translated continuations. -/
  mapNode :
    {pos : P.A} →
    {γ : Γ pos} →
    {A B : Q.B (l.toFunA pos) → Type w} →
    (∀ d, A d → B d) →
    syn₁.Node agent₁ pos γ A →
    syn₂.Node agent₂ pos γ B

/--
Map a lens-executed whole-tree strategy along a local homomorphism, while also
mapping its leaf output family.

The recursion follows runtime directions through `PathAlong l spec`; the lens
maps each runtime direction back to the corresponding control branch.
-/
def map
    {syn₁ : SyntaxOver l Agent₁ Γ} {agent₁ : Agent₁}
    {syn₂ : SyntaxOver l Agent₂ Γ} {agent₂ : Agent₂}
    (η : Hom syn₁ agent₁ syn₂ agent₂) :
    {spec : PFunctor.FreeM P α} → {ctxs : Decoration Γ spec} →
    {A B : PFunctor.FreeM.PathAlong l spec → Type w} →
    (∀ path, A path → B path) →
    StrategyOver syn₁ agent₁ spec ctxs A →
    StrategyOver syn₂ agent₂ spec ctxs B
  | PFunctor.FreeM.pure _, _, _, _, f, out => f ⟨⟩ out
  | PFunctor.FreeM.liftBind pos _, ⟨_, ctxs⟩, _, _, f, stratNode =>
      η.mapNode
        (fun d =>
          map η (ctxs := ctxs (l.toFunB pos d))
            (fun path => f ⟨d, path⟩))
        stratNode

/--
A local homomorphism between two `StrategyOver` fibers while changing the
node-local context through `φ`.

This is the context-changing analogue of `StrategyOver.Hom`: the source node
at context value `γ` is translated to a target node at context value `φ γ`.
-/
structure ContextHom
    {Δ : P.A → Type vΔ}
    (syn₁ : SyntaxOver l Agent₁ Γ) (agent₁ : Agent₁)
    (syn₂ : SyntaxOver l Agent₂ Δ) (agent₂ : Agent₂)
    (φ : ∀ pos, Γ pos → Δ pos) where
  /-- Translate a source node object at context value `γ` into the target node
  object at context value `φ pos γ`, given a map of the already-translated
  continuations. -/
  mapNode :
    {pos : P.A} →
    {γ : Γ pos} →
    {A B : Q.B (l.toFunA pos) → Type w} →
    (∀ d, A d → B d) →
    syn₁.Node agent₁ pos γ A →
    syn₂.Node agent₂ pos (φ pos γ) B

/--
Map a whole-tree strategy across a local context-changing homomorphism.

The context decoration is mapped structurally by the same context map `φ`.
-/
def mapContext
    {Δ : P.A → Type vΔ}
    {syn₁ : SyntaxOver l Agent₁ Γ} {agent₁ : Agent₁}
    {syn₂ : SyntaxOver l Agent₂ Δ} {agent₂ : Agent₂}
    {φ : ∀ pos, Γ pos → Δ pos}
    (η : ContextHom syn₁ agent₁ syn₂ agent₂ φ) :
    {spec : PFunctor.FreeM P α} → {ctxs : Decoration Γ spec} →
    {Out : PFunctor.FreeM.PathAlong l spec → Type w} →
    StrategyOver syn₁ agent₁ spec ctxs Out →
    StrategyOver syn₂ agent₂ spec (Decoration.map φ spec ctxs) Out
  | PFunctor.FreeM.pure _, _, _, out => out
  | PFunctor.FreeM.liftBind pos _, ⟨_, ctxs⟩, _, stratNode =>
      η.mapNode
        (fun d =>
          mapContext η (ctxs := ctxs (l.toFunB pos d)))
        stratNode

/--
A context-changing homomorphism between functorial shapes, natural in recursive
continuation maps.

The naturality field is the reason `mapContext` commutes with
`ShapeOver.mapOutput`: translating a node after mapping its continuations is
the same as mapping continuations after translating the node.
-/
structure ShapeContextHom
    {Δ : P.A → Type vΔ}
    (shape₁ : ShapeOver l Agent₁ Γ) (agent₁ : Agent₁)
    (shape₂ : ShapeOver l Agent₂ Δ) (agent₂ : Agent₂)
    (φ : ∀ pos, Γ pos → Δ pos)
    extends ContextHom shape₁.toSyntaxOver agent₁ shape₂.toSyntaxOver agent₂ φ where
  mapNode_map :
    {pos : P.A} →
    {γ : Γ pos} →
    {A B C D : Q.B (l.toFunA pos) → Type w} →
    (f₁ : ∀ d, A d → B d) →
    (f₂ : ∀ d, A d → C d) →
    (g₁ : ∀ d, B d → D d) →
    (g₂ : ∀ d, C d → D d) →
    (comm : ∀ d x, g₁ d (f₁ d x) = g₂ d (f₂ d x)) →
    (node : shape₁.Node agent₁ pos γ A) →
    mapNode g₁ (shape₁.map f₁ node) =
      shape₂.map g₂ (mapNode f₂ node)

/--
The whole-tree strategy induced by `SyntaxOver.forAgent syn agent` is the
`agent` fiber of the original participant-indexed whole-tree strategy.
-/
theorem forAgent
    (syn : SyntaxOver l Agent Γ) (agent : Agent) :
    {spec : PFunctor.FreeM P α} →
    (ctxs : Decoration Γ spec) →
    {Out : PFunctor.FreeM.PathAlong l spec → Type w} →
    StrategyOver (SyntaxOver.forAgent syn agent) PUnit.unit spec ctxs Out =
      StrategyOver syn agent spec ctxs Out
  | .pure _, _, _ => rfl
  | .liftBind pos rest, ⟨γ, ctxs⟩, Out => by
      change syn.Node agent pos γ _ = syn.Node agent pos γ _
      congr 1
      funext d
      exact forAgent syn agent
        (ctxs := ctxs (l.toFunB pos d))
        (Out := fun path => Out ⟨d, path⟩)

/--
Whole-tree families for `SyntaxOver.comap f syn` are exactly families for `syn`
evaluated on the mapped decoration.
-/
theorem comap {Δ : P.A → Type vΔ}
    (syn : SyntaxOver l Agent Δ) (f : ∀ pos, Γ pos → Δ pos) :
    {agent : Agent} →
    {spec : PFunctor.FreeM P α} →
    (ctxs : Decoration Γ spec) →
    {Out : PFunctor.FreeM.PathAlong l spec → Type w} →
    StrategyOver (SyntaxOver.comap f syn) agent spec ctxs Out =
      StrategyOver syn agent spec (Decoration.map f spec ctxs) Out
  | _, .pure _, _, _ => rfl
  | agent, .liftBind pos rest, ⟨γ, ctxs⟩, Out => by
      simp only [StrategyOver, SyntaxOver.comap]
      congr 1
      funext d
      exact comap syn f (agent := agent) (ctxs := ctxs (l.toFunB pos d))

end StrategyOver

namespace ShapeOver

variable {l : PFunctor.Lens P Q}
variable {Agent : Type a} {Γ : P.A → Type vΓ}

/--
View a functorial shape as a local strategy homomorphism on one agent fiber.
-/
def toStrategyHom
    (shape : ShapeOver l Agent Γ) (agent : Agent) :
    StrategyOver.Hom shape.toSyntaxOver agent shape.toSyntaxOver agent where
  mapNode f node := shape.map f node

/--
Map leaf outputs through a whole lens-executed strategy.

This is the recursive global form of the local `ShapeOver.map` field. The
runtime path index is `PathAlong l spec`, so it applies equally to plain type trees
and to control trees such as `Oracle.TypeTree` executed through a lens.
-/
def mapOutput
    (shape : ShapeOver l Agent Γ)
    {agent : Agent}
    {spec : PFunctor.FreeM P α}
    (ctxs : Decoration Γ spec) :
    {A B : PFunctor.FreeM.PathAlong l spec → Type w} →
    (∀ path, A path → B path) →
    StrategyOver shape.toSyntaxOver agent spec ctxs A →
    StrategyOver shape.toSyntaxOver agent spec ctxs B :=
  match spec, ctxs with
  | .pure _, _ => fun f out => f ⟨⟩ out
  | .liftBind pos _, ⟨γ, ctxsRest⟩ => fun f node =>
      shape.map
        (agent := agent)
        (γ := γ)
        (fun d =>
          mapOutput shape (ctxs := ctxsRest (l.toFunB pos d))
            (fun path => f ⟨d, path⟩))
        node

/--
Context-changing strategy maps commute with functorial output maps.
-/
theorem _root_.Interaction.StrategyOver.mapContext_mapOutput
    {Agent₁ : Type a} {Agent₂ : Type u}
    {Δ : P.A → Type vΔ}
    {shape₁ : ShapeOver l Agent₁ Γ} {agent₁ : Agent₁}
    {shape₂ : ShapeOver l Agent₂ Δ} {agent₂ : Agent₂}
    {φ : ∀ pos, Γ pos → Δ pos}
    (η : StrategyOver.ShapeContextHom shape₁ agent₁ shape₂ agent₂ φ) :
    {spec : PFunctor.FreeM P α} → {ctxs : Decoration Γ spec} →
    {A B : PFunctor.FreeM.PathAlong l spec → Type w} →
    (f : ∀ path, A path → B path) →
    (strat : StrategyOver shape₁.toSyntaxOver agent₁ spec ctxs A) →
    StrategyOver.mapContext η.toContextHom (ctxs := ctxs)
        (ShapeOver.mapOutput shape₁ (ctxs := ctxs) f strat) =
      ShapeOver.mapOutput shape₂ (ctxs := Decoration.map φ spec ctxs) f
        (StrategyOver.mapContext η.toContextHom (ctxs := ctxs) strat)
  | PFunctor.FreeM.pure _, _, _, _, _, _ => rfl
  | PFunctor.FreeM.liftBind pos rest, ⟨_, ctxs⟩, _, _, f, stratNode => by
      simp only [StrategyOver.mapContext, ShapeOver.mapOutput]
      exact η.mapNode_map
        (fun d =>
          ShapeOver.mapOutput shape₁ (ctxs := ctxs (l.toFunB pos d))
            (fun path => f ⟨d, path⟩))
        (fun d =>
          StrategyOver.mapContext η.toContextHom
            (ctxs := ctxs (l.toFunB pos d)))
        (fun d =>
          StrategyOver.mapContext η.toContextHom
            (ctxs := ctxs (l.toFunB pos d)))
        (fun d =>
          ShapeOver.mapOutput shape₂
            (ctxs := Decoration.map φ (rest (l.toFunB pos d)) (ctxs (l.toFunB pos d)))
            (fun path => f ⟨d, path⟩))
        (fun d x =>
          StrategyOver.mapContext_mapOutput η (ctxs := ctxs (l.toFunB pos d))
            (fun path => f ⟨d, path⟩) x)
        stratNode

/--
Whole-tree families for `ShapeOver.comap f shape` are exactly families for
`shape` evaluated on the mapped decoration.
-/
theorem family_comap {Δ : P.A → Type vΔ}
    (shape : ShapeOver l Agent Δ) (f : ∀ pos, Γ pos → Δ pos) :
    {agent : Agent} →
    {spec : PFunctor.FreeM P α} →
    (ctxs : Decoration Γ spec) →
    {Out : PFunctor.FreeM.PathAlong l spec → Type w} →
    StrategyOver (ShapeOver.comap f shape).toSyntaxOver agent spec ctxs Out =
      StrategyOver shape.toSyntaxOver agent spec (Decoration.map f spec ctxs) Out :=
  StrategyOver.comap shape.toSyntaxOver f

end ShapeOver

end Interaction


