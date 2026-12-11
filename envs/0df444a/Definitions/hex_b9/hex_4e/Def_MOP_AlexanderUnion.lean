-- Prove2me | Definitions.hex_b9.hex_4e.Def_MOP_AlexanderUnion
-- name    : MOP_AlexanderUnion
-- status  : Definition
-- author  : @Yasufumi Nakata
-- created : 2026-12-11T09:37:05.504592+00:00
-- url     : https://prove2.me/theorems/b94ef1ea-c7ce-5166-8ac3-337d00eb7070

import Definitions.hex_2c.hex_ab.Def_MOP_ConvexUnionGap
import Mathlib.Logic.Relation

noncomputable section

namespace MindUploadOpen.AlexanderUnion

open MindUploadOpen.ConvexCodes
open MindUploadOpen.SimplicialLift
open MindUploadOpen.ConvexUnionGap

def alexanderDual {n : ℕ} (K : Code n) : Code n :=
  {s | (Finset.univ \ s) ∉ K}

def Facet {n : ℕ} (K : Code n) (s : Finset (Fin n)) : Prop :=
  s ∈ K ∧ ∀ t ∈ K, s ⊆ t → t = s

def FreeFace {n : ℕ} (K : Code n) (s : Finset (Fin n)) : Prop :=
  s ∈ K ∧ ¬ Facet K s ∧ ∃! t : Finset (Fin n), Facet K t ∧ s ⊆ t

def ElementaryCollapse {n : ℕ} (K L : Code n) : Prop :=
  IsSimplicial K ∧ ∃ s : Finset (Fin n), FreeFace K s ∧
    L = {t | t ∈ K ∧ ¬ s ⊆ t}

def Collapses {n : ℕ} (K L : Code n) : Prop :=
  Relation.ReflTransGen (ElementaryCollapse (n := n)) K L

def Collapsible {n : ℕ} (K : Code n) : Prop :=
  Collapses K ∅

def ConvexUnionRepresentable {n : ℕ} (K : Code n) : Prop :=
  ∃ d : ℕ, UnionRepresentable n d K

end MindUploadOpen.AlexanderUnion


