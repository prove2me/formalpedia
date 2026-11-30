-- Prove2me | Definitions.hex_d8.hex_dc.Def_HoneycombBridgeMassSupport
-- name    : HoneycombBridgeMassSupport
-- status  : Definition
-- author  : @dbenbenn
-- created : 2026-11-30T13:49:30.447573+00:00
-- url     : https://prove2.me/theorems/d8dcf006-4e99-5461-86d0-e288bb39ad0a
-- title:
--   Honeycomb strips, strict bridges and the critical bridge mass B_h (OpenAI's strict honeycomb bridge mass challenge)
-- statement:
--   The definitions of OpenAI's comparator challenge `HoneycombBridgeMassSupport` (result family 237), everything before the challenge's theorem in `lean/ComparatorChallenges/HoneycombBridgeMassSupport.lean`.
--
--   **Centers and adjacency** (`Center`, `up`, `down`, `Adj`). A center is a triangle $(i,j,s)$ of the unit triangular tiling with one horizontal edge direction, $i,j\in\mathbb Z$, $j$ its row, $s$ telling whether it points up; these are the vertices of the dual honeycomb lattice. $\mathrm{up}(i,j)$ is adjacent exactly to $\mathrm{down}(i,j)$, $\mathrm{down}(i,j-1)$ and $\mathrm{down}(i-1,j)$; $\mathrm{down}(i,j)$ exactly to $\mathrm{up}(i,j)$, $\mathrm{up}(i,j+1)$ and $\mathrm{up}(i+1,j)$.
--
--   **Positions and ports** (`rowSpacing`, `centerPosition`, `Port`, `Port.position`). With row spacing $\sqrt3/2$, an up triangle's centroid is $(i+j/2+1/2,\ \tfrac{\sqrt3}{2}(j+1/3))$ and a down triangle's $(i+j/2+1,\ \tfrac{\sqrt3}{2}(j+2/3))$. A port of a set $D$ of centers is an adjacent pair (inside $\in D$, outside $\notin D$), placed at the midpoint of the two centroids. Ports are defined here but not used by the bridge mass.
--
--   **Traces and weights** (`IsTrace`, `kappa`, `weight`). A trace in $D$ is a list of pairwise distinct centers in $D$, consecutive ones adjacent. Its weight is $\kappa^{m}$ with $m$ the number of centers and $\kappa=(2+\sqrt2)^{-1/2}$, the critical weight; the port half-edges at the ends carry no factor.
--
--   **Strict bridges and bridge mass** (`strip`, `StrictBridge`, `bridgeMass`). The strip of height $h$ is the set of centers in rows $0\le j<h$. A strict bridge of height $h$ is a trace in the strip starting at $\mathrm{up}(0,0)$ (the triangle on a fixed bottom port) and ending at some $\mathrm{down}(i,h-1)$ (a triangle on a top port). $B_0=1$, and for $h\ge1$, $B_h\in[0,\infty]$ is the sum of the weights of all strict bridges of height $h$.
--
--   **The estimate** (`FiniteBridgeMassEstimate`). The proposition that there are real $c,C>0$ with $c(1+h)^{-1/4}\le B_h\le C(1+h)^{-1/4}$ for every natural number $h$.
--
--   Source: OpenAI's openai/math, result family 237, comparator challenge `lean/ComparatorChallenges/HoneycombBridgeMassSupport.lean` at commit 3344da5 (Apache License 2.0), copied unchanged apart from the import, narrowed to the one Mathlib module the definitions use, and the docstring of the estimate, which named the preprint's proposition (Proposition 2.1, item 1). Preprint: OpenAI, [Critical honeycomb chords with prescribed boundary endpoints](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf) (September 26, 2026), Section 2, p. 4.
-- source:
--   OpenAI, "Critical honeycomb chords with prescribed boundary endpoints" (preprint, September 26, 2026), Section 2, p. 4, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Critical-honeycomb-chords-with-prescribed-boundary-endpoints-September-26-2026/main.pdf; OpenAI Math Release, result family 237; comparator challenge https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/HoneycombBridgeMassSupport.lean, Apache License 2.0

import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace OAI

namespace CriticalHoneycomb
open scoped ENNReal

abbrev Center := ℤ × ℤ × Bool

def up (i j : ℤ) : Center := (i, j, true)
def down (i j : ℤ) : Center := (i, j, false)

/-- Adjacency across a full triangular edge. -/
def Adj (v w : Center) : Prop :=
  if v.2.2 then
    w.2.2 = false ∧ ((w.1 = v.1 ∧ w.2.1 = v.2.1) ∨
      (w.1 = v.1 ∧ w.2.1 = v.2.1 - 1) ∨
      (w.1 = v.1 - 1 ∧ w.2.1 = v.2.1))
  else
    w.2.2 = true ∧ ((w.1 = v.1 ∧ w.2.1 = v.2.1) ∨
      (w.1 = v.1 ∧ w.2.1 = v.2.1 + 1) ∨
      (w.1 = v.1 + 1 ∧ w.2.1 = v.2.1))

noncomputable def rowSpacing : ℝ := Real.sqrt 3 / 2

/-- The fixed Euclidean embedding in the unit triangular tiling. -/
noncomputable def centerPosition (v : Center) : ℝ × ℝ :=
  if v.2.2 then
    ((v.1 : ℝ) + (v.2.1 : ℝ) / 2 + 1 / 2,
      rowSpacing * ((v.2.1 : ℝ) + 1 / 3))
  else
    ((v.1 : ℝ) + (v.2.1 : ℝ) / 2 + 1,
      rowSpacing * ((v.2.1 : ℝ) + 2 / 3))

/-- A midpoint port, oriented into the triangle domain. -/
structure Port (D : Set Center) where
  inside : Center
  outside : Center
  adjacent : Adj inside outside
  inside_mem : inside ∈ D
  outside_not_mem : outside ∉ D

noncomputable def Port.position {D : Set Center} (p : Port D) : ℝ × ℝ :=
  ((centerPosition p.inside).1 / 2 + (centerPosition p.outside).1 / 2,
    (centerPosition p.inside).2 / 2 + (centerPosition p.outside).2 / 2)

/-- A simple center trace, with no premature boundary exit. -/
def IsTrace (D : Set Center) (p : List Center) : Prop :=
  p.Nodup ∧ p.IsChain Adj ∧ ∀ v ∈ p, v ∈ D

noncomputable def kappa : ℝ := (2 + Real.sqrt 2) ^ (-(1 : ℝ) / 2)

/-- Length counts centers; the port half-edges contribute no factors. -/
noncomputable def weight (p : List Center) : ℝ≥0∞ :=
  ENNReal.ofReal (kappa ^ p.length)

/-- The source's strip and tilt-compatible terminal support. -/
def strip (h : ℕ) : Set Center := {v | 0 ≤ v.2.1 ∧ v.2.1 < (h : ℤ)}
def StrictBridge (h : ℕ) :=
  {p : List Center // IsTrace (strip h) p ∧ p.head? = some (up 0 0) ∧
    ∃ i : ℤ, p.getLast? = some (down i ((h : ℤ) - 1))}
noncomputable def bridgeMass (h : ℕ) : ℝ≥0∞ :=
  if h = 0 then 1 else ∑' p : StrictBridge h, weight p.val

def FiniteBridgeMassEstimate : Prop :=
  ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ h : ℕ,
    ENNReal.ofReal (c * (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4)) ≤ bridgeMass h ∧
    bridgeMass h ≤ ENNReal.ofReal (C * (1 + (h : ℝ)) ^ (-(1 : ℝ) / 4))

end CriticalHoneycomb

end OAI


