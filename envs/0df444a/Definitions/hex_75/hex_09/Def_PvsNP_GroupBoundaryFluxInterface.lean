-- Prove2me | Definitions.hex_75.hex_09.Def_PvsNP_GroupBoundaryFluxInterface
-- name    : PvsNP_GroupBoundaryFluxInterface
-- status  : Definition
-- author  : @Jie Luo
-- created : 2026-12-05T19:33:47.33064+00:00
-- url     : https://prove2.me/theorems/75097fc3-e583-57fa-84fd-512c5b7c38f6
-- title:
--   Group-valued overlap walks and local flux
-- statement:
--   Directed overlap paths, ordered group weights, and local group flux on edge labels.
-- source:
--   Radix transport and directed overlap-graph group products.

import Mathlib

set_option autoImplicit false

namespace PvsNP.GroupBoundaryFlux

universe u v w

variable {Vertex : Type u} {Edge : Type v} {G : Type w} [Group G]
variable {src dst : Edge → Vertex}

/-- Consecutive windows in a line are a walk in the overlap graph. -/
inductive Walk (src dst : Edge → Vertex) : Vertex → Vertex → Type (max u v) where
  | nil (a : Vertex) : Walk src dst a a
  | cons (e : Edge) {b : Vertex} : Walk src dst (dst e) b → Walk src dst (src e) b

namespace Walk

def append {a b c : Vertex} (first : Walk src dst a b) (second : Walk src dst b c) :
    Walk src dst a c :=
  match first with
  | .nil _ => second
  | .cons e rest => .cons e (rest.append second)

def weight (label : Edge → G) {a b : Vertex} : Walk src dst a b → G
  | .nil _ => 1
  | .cons e rest => label e * rest.weight label

def single (e : Edge) : Walk src dst (src e) (dst e) := .cons e (.nil (dst e))

def length {a b : Vertex} : Walk src dst a b → ℕ
  | .nil _ => 0
  | .cons _ rest => rest.length + 1

end Walk

def localFlux (old next : Edge → G) (potential : Vertex → G) : Prop :=
  ∀ e, next e = (potential (src e))⁻¹ * old e * potential (dst e)

end PvsNP.GroupBoundaryFlux


