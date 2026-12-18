-- Prove2me | Definitions.hex_b4.hex_6a.Def_OptCorrEqEFG_GameTables
-- name    : OptCorrEqEFG_GameTables
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-12-17T21:39:21.450944+00:00
-- url     : https://prove2.me/theorems/b46a27da-16cd-5da7-96b9-b6a7a4af66dd
-- title:
--   Working-tape representation of extensive-form game tables
-- statement:
--   The work tapes store a finite game as a player count, action counts grouped by information set, and a row for each node. Each row records the node kind and the incoming labelled edge, if one exists. A threshold instance also includes a rational objective vector and threshold. Indices use unary work tapes and rational fields use binary work tapes. Reading these fields back recovers the original threshold instance.
-- source:
--   Cheval, Horn, Paul and Shirmohammadi, On the Complexity of the Optimal Correlated Equilibria in Extensive-Form Games, https://arxiv.org/abs/2507.11509v2, Section 2, Appendix A.1, and Appendix H.1, equations (34)–(40). The concrete serialization is the mission’s EFGData and ThrData encoding.

import Definitions.hex_b8.hex_b6.Def_OptCorrEqEFG_Problems
import Definitions.hex_83.hex_39.Def_BuhaiPapers_Background_PolyTime_Rat

set_option autoImplicit false
namespace OptCorrEqEFG.GameTables
open Turing.MultiTapeTM

/-- Internal table fields. Kind tags are 0 for leaf, 1 for chance and 2 for player.
Edge tags are 0 for root, 1 for chance and 2 for a player action. -/
abbrev Kind := ℕ × List ℚ × ℕ × ℕ
abbrev Edge := ℕ × ℕ × ℚ × ℕ
abbrev Row := Kind × Edge
abbrev Data := ℕ × List (List ℕ) × List Row × List ℚ × ℚ

def kind (k : FlatKind) : Kind :=
  match k with
  | .leaf u => (0,u,0,0)
  | .chance => (1,[],0,0)
  | .player i I => (2,[],i,I)

def edge : Option (ℕ × (ℚ ⊕ ℕ)) → Edge
  | none => (0,0,0,0)
  | some (p,.inl q) => (1,p,q,0)
  | some (p,.inr a) => (2,p,0,a)

def repr (x : ThrData) : Data :=
  (x.game.n,x.game.acts,x.game.nodes.map (fun r => (kind r.1,edge r.2)),x.obj,x.thr)

def flatKind (k : Kind) : FlatKind :=
  if k.1=0 then .leaf k.2.1 else if k.1=1 then .chance else .player k.2.2.1 k.2.2.2
def flatEdge (e : Edge) : Option (ℕ × (ℚ ⊕ ℕ)) :=
  if e.1=0 then none else some (e.2.1,if e.1=1 then .inl e.2.2.1 else .inr e.2.2.2)
def asThreshold (d : Data) : ThrData :=
  ⟨⟨d.1,d.2.1,d.2.2.1.map (fun r => (flatKind r.1,flatEdge r.2))⟩,d.2.2.2.1,d.2.2.2.2⟩

/-- Indices and counts are unary on working tapes. Rational fields retain binary encoding.
The original problem's input and output encodings are unchanged. -/
abbrev encKind := encPair encUnary (encPair (encList Encoding.encRat) (encPair encUnary encUnary))
abbrev encEdge := encPair encUnary (encPair encUnary (encPair Encoding.encRat encUnary))
abbrev encRow := encPair encKind encEdge
abbrev encData := encPair encUnary (encPair (encList (encList encUnary))
  (encPair (encList encRow) (encPair (encList Encoding.encRat) Encoding.encRat)))

@[simp] theorem asThreshold_repr (x : ThrData) : asThreshold (repr x) = x := by
  rcases x with ⟨⟨n,acts,nodes⟩,o,t⟩
  have k (a : FlatKind) : flatKind (kind a) = a := by cases a <;> rfl
  have e (a : Option (ℕ × (ℚ ⊕ ℕ))) : flatEdge (edge a) = a := by rcases a with _|⟨p,q|j⟩ <;> rfl
  simp [asThreshold,repr,List.map_map,Function.comp_def,k,e]
end OptCorrEqEFG.GameTables


