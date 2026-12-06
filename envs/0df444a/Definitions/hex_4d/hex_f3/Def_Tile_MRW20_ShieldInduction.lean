-- Prove2me | Definitions.hex_4d.hex_f3.Def_Tile_MRW20_ShieldInduction
-- name    : Tile_MRW20_ShieldInduction
-- status  : Definition
-- author  : @FormallyCorrect
-- created : 2026-11-13T19:54:49.30747+00:00
-- url     : https://prove2.me/theorems/4df3d29a-64de-4e5f-8c3b-7c503da5d60c
-- title:
--   Tile.MRW20.ShieldInduction
-- statement:
--   MRW20 Lemma 3.1, the induction.
--
--   Definition layer of module `Tile.MRW20.ShieldInduction` from the Lean formalization of Meunier, Regnault and Woods, *The program-size complexity of self-assembled paths* (STOC 2020, arXiv:2002.04012), repository commit `6908db938`: the module's definitions, structures and instances, together with the lemmas those definitions depend on, copied verbatim. Project imports point at the sibling definition bundles; the remaining proofs of the module are in the theorem nodes of the MRW20 mission.
-- source:
--   https://github.com/xiangyazi24/tile/blob/6908db9385738a95b98fe98a5c1a4536b898e1aa/Tile/MRW20/ShieldInduction.lean

import Definitions.hex_53.hex_33.Def_Tile_MRW20_Definitions
import Definitions.hex_55.hex_02.Def_Tile_MRW20_RegionD
import Definitions.hex_a4.hex_38.Def_Tile_MRW20_Route_Candidate

namespace Tile

namespace MRW20

open Geometry Geometry.Planar ATAM ATAM.Paths

variable {Label : Type*} [DecidableEq Label]

section Carriers

variable {law : Model.InteractionLaw (GluePort Label)}

/-- **Row 36 helper.** The micro displacement `q·P_iP_j` (scale four). -/
def shiftPt (P : TypedPath 2 law) (i j : ℕ) (q : ℤ) : Point :=
  (4 * (q * (pathPos P j 0 - pathPos P i 0)), 4 * (q * (pathPos P j 1 - pathPos P i 1)))

/-- **Row 36 helper.** `x ∈ E[P_{a..b}] + q·P_iP_j`: a micro point `t ∈ [4a, 4b]` of `E[P]`,
translated by `q·P_iP_j`. -/
def TransEmb (P : TypedPath 2 law) (i j a b : ℕ) (q : ℤ) (x : Point) : Prop :=
  ∃ t, 4 * a ≤ t ∧ t ≤ 4 * b ∧ x = embPt P t + shiftPt P i j q

/-- **Row 36 helper** (mrw. 1936, 1945).  `x` is on the closed exit half-segment
`[P_k, l^k(0)]`: a micro point `t ∈ [4k, 4k + 2]` of `E[P]`. -/
def ExitHalfPoint (P : TypedPath 2 law) (k : ℕ) (x : Point) : Prop :=
  ∃ t, 4 * k ≤ t ∧ t ≤ 4 * k + 2 ∧ embPt P t = x

/-- **Row 36 helper.** The point `L_m(n)` of the south ray from `pos(P_m)` (`domRay`). -/
def domRayPt (P : TypedPath 2 law) (m n : ℕ) : Point :=
  (4 * pathPos P m 0, 4 * pathPos P m 1 - n)

/-- **Row 36, H1(b) piece** (mrw. 1929–1931).  On the parameter window `[b, b + 4(q − p)]`
the curve `f` runs along `E[P_{p..q}] + r·P_iP_j`, forward (`rev = false`) or reversed. -/
def CurvePiece (P : TypedPath 2 law) (i j : ℕ) (f : ℤ → Point) (b : ℤ) (p q r : ℕ)
    (rev : Bool) : Prop :=
  ∀ n : ℕ, n ≤ 4 * (q - p) →
    f (b + n) = embPt P (if rev then 4 * q - n else 4 * p + n) + shiftPt P i j r

/-- **Row 36, H1** (mrw. 1928–1931).  `f` (read on `z ≤ 0`) is a simple curve which is the
concatenation of (a) `L_{m₀}^← + s·P_iP_j` (the parameters `z ≤ a`) and (b) a concatenation of
embeddings of translations (by `r·P_iP_j`, `r ≥ 0`) of segments `P_{p..q}` of `P_{i+1..k}`
(the window `[a, 0]`, pieces seamed at their end tiles, zero-length pieces allowed), ending at
`f 0 = pos(P_m)` with `i + 1 ≤ m ≤ k`.  `s` and the cutoff `a` are the data of H1 (draft (a)2). -/
structure StateCurveShape (P : TypedPath 2 law) (i j k m₀ m s : ℕ) (a : ℤ) (f : ℤ → Point) :
    Prop where
  cutoff_nonpos : a ≤ 0
  step : ∀ z : ℤ, z < 0 → UnitStep (f z) (f (z + 1))
  simple : ∀ z z' : ℤ, z ≤ 0 → z' ≤ 0 → f z = f z' → z = z'
  endpoint : f 0 = scale4Position (pathPos P m)
  tail : ∀ n : ℕ, f (a - n) = domRayPt P m₀ n + shiftPt P i j s
  pieces : ∃ (N : ℕ) (b : ℕ → ℤ) (p q r : ℕ → ℕ) (rev : ℕ → Bool), b 0 = a ∧ b N = 0 ∧
    ∀ l < N, i + 1 ≤ p l ∧ p l ≤ q l ∧ q l ≤ k ∧
      b (l + 1) = b l + 4 * ((q l : ℤ) - p l) ∧ CurvePiece P i j f (b l) (p l) (q l) (r l) (rev l)
  m_lo : i + 1 ≤ m
  m_hi : m ≤ k

/-- **Row 36, the curve `g_n`** (mrw. 1937–1939):
`g_n = concat(f_n, E[P_{m..k}], [P_k, l^k(0)], l^k)`, as a set of micro points. -/
def StateBoundaryPoint (P : TypedPath 2 law) (k m : ℕ) (f : ℤ → Point) (x : Point) : Prop :=
  (∃ z : ℤ, z ≤ 0 ∧ f z = x) ∨ (∃ t, 4 * m ≤ t ∧ t ≤ 4 * k + 2 ∧ embPt P t = x) ∨
    OnOpenRay (glueMid P k) north x

/-- **Row 36b helper.** The initial curve `f₀ = L_{m₀}^←` (mrw. 1978), normalised with
endpoint `f₀ 0 = pos(P_{m₀})`. -/
def initialCurve (P : TypedPath 2 law) (m₀ : ℕ) : ℤ → Point :=
  fun z => (4 * pathPos P m₀ 0, 4 * pathPos P m₀ 1 + z)

/-- **Row 36i helper** (mrw. 2108–2109).  The Case-B curve
`f_{n+1} = concat(f_n, E[P_{a..m}]^←) + t·P_iP_j`, normalised with endpoint at `0`:
the old curve is shifted by `4(m − a)` parameters, the window `[−4(m − a), 0]` runs along
`E[P_{a..m}]` backwards from `P_m` to `P_a`. -/
def caseBCurve (P : TypedPath 2 law) (i j a m t : ℕ) (f : ℤ → Point) : ℤ → Point :=
  fun z => if z ≤ -(4 * ((m : ℤ) - a)) then f (z + 4 * ((m : ℤ) - a)) + shiftPt P i j t
    else embPt P (4 * a + (-z).toNat) + shiftPt P i j t

/-- **Row 36i helper.** The cutoff of `caseBCurve` (the old cutoff, shifted). -/
def caseBCutoff (a m : ℕ) (a₀ : ℤ) : ℤ := a₀ - 4 * ((m : ℤ) - a)

/-- **Row 36e helper** (mrw. 2099–2101).  `(a, t)` is a contact: `u ≤ a ≤ m`, `t ≥ 1` and
`pos(P_a) + t·P_iP_j = pos(P_{m'})` for some `m' ∈ {i+1, …, k}`. -/
def ContactCandidate (P : TypedPath 2 law) (i j k u m a t m' : ℕ) : Prop :=
  u ≤ a ∧ a ≤ m ∧ 1 ≤ t ∧ i + 1 ≤ m' ∧ m' ≤ k ∧
    pathPos P a + (t : ℤ) • (pathPos P j - pathPos P i) = pathPos P m'

/-- **Row 36e** (mrw. 2099–2101).  `(a, t)` is the largest contact pair, ordered first by `a`,
then by `t`, with target index `m'` (`m_{n+1}`). -/
structure ExtremalContact (P : TypedPath 2 law) (i j k u m a t m' : ℕ) : Prop where
  cand : ContactCandidate P i j k u m a t m'
  max : ∀ a' t' q, ContactCandidate P i j k u m a' t' q → a' < a ∨ (a' = a ∧ t' ≤ t)

/-- **Row 36k helper.** The measure `k − m` of a state. -/
def stateMeasure (k m : ℕ) : ℕ := k - m

end Carriers

section States

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

/-- **Row 36, H2** (mrw. 1932).  `f` is entirely in `C` and meets `c` exactly once, at its
endpoint `f 0 = pos(P_m)`. -/
def StateCurveInWorkspace (h : IsShield S P i j k) (f : ℤ → Point) : Prop :=
  ∀ z : ℤ, z ≤ 0 → h.cut.ClosedRight (f z) ∧ (h.cut.OnCut (f z) ↔ z = 0)

/-- **Row 36, H3** (mrw. 1933–1934).  For every integer `q > 0`, `f + q·P_iP_j` meets neither
`f` nor `c`. -/
def StateCurveSeparated (h : IsShield S P i j k) (f : ℤ → Point) : Prop :=
  ∀ q : ℕ, 1 ≤ q → (∀ z z' : ℤ, z ≤ 0 → z' ≤ 0 → f z + shiftPt P i j q ≠ f z') ∧
    ∀ z : ℤ, z ≤ 0 → ¬h.cut.OnCut (f z + shiftPt P i j q)

/-- **Row 36, H4** (mrw. 1935–1939, typed form B7).  `i + 1 ≤ u ≤ m ≤ v ≤ k`,
`pos(P_u) + P_iP_j = pos(P_v)` with `P_u`, `P_v` of the same tile type (typed H4, B7: the
seam of the pump), and `E[P_{u..m}] + P_iP_j` meets `c` and `g_n` only at
`pos(P_v)` (that point is on both: `i + 1 ≤ v ≤ k`). -/
structure StateContact (h : IsShield S P i j k) (u m v : ℕ) (f : ℤ → Point) : Prop where
  lo : i + 1 ≤ u
  um : u ≤ m
  mv : m ≤ v
  hi : v ≤ k
  shift : pathPos P v - pathPos P u = pathPos P j - pathPos P i
  typed : (pathNode P u).2 = (pathNode P v).2
  cut_once : ∀ x, TransEmb P i j u m 1 x → h.cut.OnCut x → x = scale4Position (pathPos P v)
  bdry_once : ∀ x, TransEmb P i j u m 1 x → StateBoundaryPoint P k m f x →
    x = scale4Position (pathPos P v)

/-- **Rows 36i/36j** (S40): H1–H3 only.  Not an ordinary state. -/
structure PartialState (h : IsShield S P i j k) (m₀ m s : ℕ) (a : ℤ) (f : ℤ → Point) :
    Prop where
  shape : StateCurveShape P i j k m₀ m s a f
  inC : StateCurveInWorkspace h f
  sep : StateCurveSeparated h f

/-- **Row 36** (mrw. 1923–1940).  An ordinary induction state `(u, m, v, f)`: exactly H1–H4.
`m₀` is the dominant index of the shield (row 21) and `s, a` the H1 data. -/
structure OrdinaryState (h : IsShield S P i j k) (m₀ u m v s : ℕ) (a : ℤ) (f : ℤ → Point) :
    Prop extends PartialState h m₀ m s a f where
  contact : StateContact h u m v f

/-- **Row 36c, the special case** (mrw. 1942–1946; SC-H4′, D1.3).  H1–H3, `i + 1 ≤ u ≤ m ≤ k`,
`v = k`: `pos(P_u) + P_iP_j = pos(P_k)` (same tile type, typed seam) and `pos(P_{u+1}) + P_iP_j = pos(P_{k+1})`, and
`E[P_{u..m}] + P_iP_j` meets `c`, and `g_n`, only inside `[P_k, l^k(0)]`. -/
structure SpecialState (h : IsShield S P i j k) (m₀ u m s : ℕ) (a : ℤ) (f : ℤ → Point) :
    Prop extends PartialState h m₀ m s a f where
  lo : i + 1 ≤ u
  um : u ≤ m
  m_le_k : m ≤ k
  shift_k : pathPos P k - pathPos P u = pathPos P j - pathPos P i
  typed : (pathNode P u).2 = (pathNode P k).2
  shift_k1 : pathPos P (k + 1) - pathPos P (u + 1) = pathPos P j - pathPos P i
  cut_half : ∀ x, TransEmb P i j u m 1 x → h.cut.OnCut x → ExitHalfPoint P k x
  bdry_half : ∀ x, TransEmb P i j u m 1 x → StateBoundaryPoint P k m f x → ExitHalfPoint P k x

variable (S P) in
/-- **Rows 36, 36c, 36h, 36j** (Def. 6 with vector, draft (a)9).  `P` is pumpable with pumping
vector `P_iP_j`: some pair `p < q` pumps and `P_pP_q = P_iP_j` (the left disjunct of
`ShieldLemmaStatement`). -/
def PumpsWithVector (i j : ℕ) : Prop :=
  ∃ p q, ∃ (hpq : p < q) (hq : q < P.nodes.length), PumpsAt S P p q hpq hq ∧
    pathPos P q - pathPos P p = pathPos P j - pathPos P i

/-- **Row 36, one completed macro-transition** (X4-1 §8).  From an ordinary state with middle
index `m`: `P` pumps with vector `P_iP_j`, or there is an ordinary state with a strictly larger
middle index.  The Claim-R intermediate tuple is never an output. -/
def MacroTransition (h : IsShield S P i j k) (m₀ m : ℕ) : Prop :=
  PumpsWithVector S P i j ∨
    ∃ u' m' v' s' : ℕ, ∃ a' : ℤ, ∃ f' : ℤ → Point, m < m' ∧ OrdinaryState h m₀ u' m' v' s' a' f'

end States

section Init

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k m₀ : ℕ}

end Init

section Extremal

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Extremal

section Termination

variable {S : System 2 Label} {P : TypedPath 2 S.glue.interactionLaw} {i j k : ℕ}

end Termination

end MRW20

end Tile


