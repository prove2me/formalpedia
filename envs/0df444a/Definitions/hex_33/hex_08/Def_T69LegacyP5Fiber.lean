-- Prove2me | Definitions.hex_33.hex_08.Def_T69LegacyP5Fiber
-- name    : T69LegacyP5Fiber
-- status  : Definition
-- author  : @hao jia
-- created : 2026-11-30T11:35:53.439675+00:00
-- url     : https://prove2.me/theorems/33088aa4-f74f-5aaf-a956-f5417f4be59b
-- title:
--   Genuine two-step P₅ insertion words, fixed real law fiber, and rectangle moves
-- statement:
--   The word space records the first chosen triangle edge and the second chosen P₄ edge. Genuine legality excludes the removed first edge and permits only the two newly created incident edges. The fiber uses real nonnegative coefficients, explicitly enforces zero on illegal words, total mass one, and all six stated edge marginals. RectangleMove requires four distinct genuine complete words whose stage-edge incidence vectors satisfy the 2×2 rectangle identity and an actual signed coefficient update whose endpoint remains in the fiber.
-- source:
--   V3-C02, frozen claim pn2-genuine-p5-six-cycle-rectangle-disconnection-v3 (MIG:V3-C02), source commit 0f99ff2d152809bffabf2e6ee787db73f78a15b7

import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.BigOperators

namespace GenuineP5RectangleDisconnection
noncomputable section

/-- The three edges of the initial triangle are numbered 0, 1, 2:
12, 13, 23. -/
abbrev InitialEdge := Fin 3
/-- Edges 0, 1, 2 are 12, 13, 23 and edges 3, 4, 5 are 14, 24, 34. -/
abbrev P4Edge := Fin 6
/-- A complete two-step word records the edge used at stages 4 and 5. -/
abbrev Word := InitialEdge × P4Edge
abbrev Law := Word → ℝ

def IsGenuine (w : Word) : Prop :=
  let i := w.1.val
  let j := w.2.val
  (j < 3 ∧ i ≠ j) ∨
    (j = 3 ∧ (i = 0 ∨ i = 1)) ∨
    (j = 4 ∧ (i = 0 ∨ i = 2)) ∨
    (j = 5 ∧ (i = 1 ∨ i = 2))

/-- The stage-4 edge marginal for an initial triangle edge. -/
def stage4Mass (p : Law) (e : InitialEdge) : ℝ :=
  ∑ j : P4Edge, p (e, j)

/-- The stage-5 edge marginal for an edge of the resulting P₄ tour. -/
def stage5Mass (p : Law) (e : P4Edge) : ℝ :=
  ∑ i : InitialEdge, p (i, e)

def targetLawFiber (p : Law) : Prop :=
  (∀ w, IsGenuine w → 0 ≤ p w) ∧
  (∀ w, ¬ IsGenuine w → p w = 0) ∧
  (∑ w : Word, p w) = 1 ∧
  (∀ e : InitialEdge, stage4Mass p e = (1 : ℝ) / 3) ∧
  (∀ e : P4Edge,
    stage5Mass p e = if e.val < 3 then (1 : ℝ) / 3 else 0)

def Fiber : Set Law := {p | targetLawFiber p}

def lambda (t : ℝ) : Law := fun w =>
  if w = (⟨0, by decide⟩, ⟨1, by decide⟩) then t else
  if w = (⟨0, by decide⟩, ⟨2, by decide⟩) then (1 : ℝ) / 3 - t else
  if w = (⟨1, by decide⟩, ⟨0, by decide⟩) then (1 : ℝ) / 3 - t else
  if w = (⟨1, by decide⟩, ⟨2, by decide⟩) then t else
  if w = (⟨2, by decide⟩, ⟨0, by decide⟩) then t else
  if w = (⟨2, by decide⟩, ⟨1, by decide⟩) then (1 : ℝ) / 3 - t else 0

def ParameterizedFiber : Set Law :=
  {p | ∃ t : ℝ, 0 ≤ t ∧ t ≤ (1 : ℝ) / 3 ∧ p = lambda t}

abbrev StageCoordinate := Sum InitialEdge P4Edge

def wordIncidence (w : Word) : StageCoordinate → ℝ := fun e =>
  if e = Sum.inl w.1 then 1 else if e = Sum.inr w.2 then 1 else 0

def wordIndicator (a : Word) : Word → ℝ := fun w => if w = a then 1 else 0

/-- One actual nonnegative, target-preserving move on four distinct genuine
complete words whose incidence vectors form a 2×2 rectangle relation. -/
def RectangleMove (p q : Law) : Prop :=
  p ∈ Fiber ∧ q ∈ Fiber ∧
    ∃ (a b c d : Word) (r : ℝ),
      a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      IsGenuine a ∧ IsGenuine b ∧ IsGenuine c ∧ IsGenuine d ∧
      (∀ e : StageCoordinate,
        wordIncidence a e + wordIncidence d e =
          wordIncidence b e + wordIncidence c e) ∧
      (∀ w : Word,
        q w = p w + r * (wordIndicator a w + wordIndicator d w -
          wordIndicator b w - wordIndicator c w))

def endpointPlus : Law := lambda ((1 : ℝ) / 3)
def endpointMinus : Law := lambda 0


end

end GenuineP5RectangleDisconnection


