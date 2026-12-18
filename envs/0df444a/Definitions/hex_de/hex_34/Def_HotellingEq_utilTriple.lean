-- Prove2me | Definitions.hex_de.hex_34.Def_HotellingEq_utilTriple
-- name    : HotellingEq_utilTriple
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:07:38.798419+00:00
-- url     : https://prove2.me/theorems/de34a347-8da8-52e9-b96d-c547ae5cf862
-- title:
--   The Hotelling-Downs model: voters, utilities, equilibria (§1.3)
-- statement:
--   The voter measure (a finite Borel measure on ℝ with no mass outside [0, R]), the closed-interval mass F(a, b), the utility u(z, {l, z, r}) = F(µ(l, z), µ(z, r)) − F(µ(l,z), µ(l,z))/2 − F(µ(z,r), µ(z,r))/2 with dummies −∞ = ⊥ and +∞ = ⊤, the neighbours of a point in a finite profile, u(s, S), u_new, strategy profiles, δ-separation, the pure Nash equilibrium of Definition 1 (no gain by moving to Pc \ S), the ϵ-equilibrium (with δ-separated deviations), the ∀-form of best-u and best-r, and the value set V. arXiv:2412.12523v2, §1.3, PDF pp. 4-6.
-- source:
--   arXiv:2412.12523v2, §1.3 preliminaries

import Mathlib

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open MeasureTheory

/-!
# The Hotelling-Downs model on a line (Bhaskar–Pyne, arXiv:2412.12523v2, §1.3, PDF pp. 4-5)

Voters are a finite Borel measure `μ` on `ℝ` concentrated on `[0, R]`; `F(a, b) = μ [a, b]` (closed
interval, atoms allowed).  A candidate at `z` whose nearest neighbours are `l` (left) and `r`
(right) receives the voters strictly nearer to `z` plus half of the atoms at the two switching
points `μ(l, z) = (l + z)/2` and `μ(z, r) = (z + r)/2`.  The dummy candidates `s₀ = −∞`,
`s_{m+1} = +∞` are encoded by `⊥ : WithBot ℝ` and `⊤ : WithTop ℝ`; on a dummy side the region is
unbounded and no atom is split.
-/

/-- Elimination of a `WithBot ℝ` value: `b` at `⊥` (the dummy `−∞`), `f a` at a real `a`. -/
def botElim {β : Sort*} (x : WithBot ℝ) (b : β) (f : ℝ → β) : β :=
  @Option.elim ℝ β x b f

/-- Elimination of a `WithTop ℝ` value: `b` at `⊤` (the dummy `+∞`), `f a` at a real `a`. -/
def topElim {β : Sort*} (x : WithTop ℝ) (b : β) (f : ℝ → β) : β :=
  @Option.elim ℝ β x b f

/-- A voter distribution on `[0, R]` (§1.3, PDF p. 4): a finite Borel measure on `ℝ` with no mass
outside `[0, R]`, `R > 0`. -/
structure VoterMeasure (R : ℝ) where
  /-- The voter measure (`F` in the paper). -/
  μ : Measure ℝ
  isFinite : IsFiniteMeasure μ
  /-- No voters outside `[0, R]`. -/
  concentrated : μ (Set.Icc 0 R)ᶜ = 0
  R_pos : 0 < R

/-- The real mass of a set of voters. -/
def massOf (μ : Measure ℝ) (A : Set ℝ) : ℝ := (μ A).toReal

/-- The paper's `F(a, b)`: the voter mass of the closed interval `[a, b]` (`0` if `a > b`). -/
def Fab (μ : Measure ℝ) (a b : ℝ) : ℝ := massOf μ (Set.Icc a b)

/-- The switching point `μ(x, y) = (x + y)/2`. -/
def mid (x y : ℝ) : ℝ := (x + y) / 2

/-- Left end of the region of a candidate at `z` with left neighbour `l` (`⊥` for the dummy). -/
def lowerBd (l : WithBot ℝ) (z : ℝ) : WithBot ℝ := botElim l ⊥ (fun x => ((mid x z : ℝ) : WithBot ℝ))

/-- Right end of the region of a candidate at `z` with right neighbour `r` (`⊤` for the dummy). -/
def upperBd (z : ℝ) (r : WithTop ℝ) : WithTop ℝ := topElim r ⊤ (fun y => ((mid z y : ℝ) : WithTop ℝ))

/-- The closed region `{y | a ≤ y ≤ b}` with possibly infinite ends. -/
def region (a : WithBot ℝ) (b : WithTop ℝ) : Set ℝ :=
  {y | a ≤ (y : WithBot ℝ) ∧ (y : WithTop ℝ) ≤ b}

/-- Atom at a finite left switching point (`0` at the dummy). -/
def atomBot (μ : Measure ℝ) (a : WithBot ℝ) : ℝ := botElim a 0 (fun x => massOf μ {x})

/-- Atom at a finite right switching point (`0` at the dummy). -/
def atomTop (μ : Measure ℝ) (b : WithTop ℝ) : ℝ := topElim b 0 (fun x => massOf μ {x})

/-- The utility `u(z, {l, z, r})` of a candidate at `z` with neighbours `l < z < r` (PDF p. 5):
`F(μ(l, z), μ(z, r)) − F(μ(l,z), μ(l,z))/2 − F(μ(z,r), μ(z,r))/2`. -/
def utilTriple (μ : Measure ℝ) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) : ℝ :=
  massOf μ (region (lowerBd l z) (upperBd z r)) - atomBot μ (lowerBd l z) / 2
    - atomTop μ (upperBd z r) / 2

/-- The nearest point of `S` strictly left of `s` (`⊥ = −∞` if none). -/
def leftNbr (S : Finset ℝ) (s : ℝ) : WithBot ℝ := (S.filter (· < s)).max

/-- The nearest point of `S` strictly right of `s` (`⊤ = +∞` if none). -/
def rightNbr (S : Finset ℝ) (s : ℝ) : WithTop ℝ := (S.filter (s < ·)).min

/-- The second nearest point of `S` on the left (`s_{i−2}`; `⊥` if it does not exist). -/
def leftNbr2 (S : Finset ℝ) (s : ℝ) : WithBot ℝ := botElim (leftNbr S s) ⊥ (fun y => leftNbr S y)

/-- The second nearest point of `S` on the right (`s_{i+2}`; `⊤` if it does not exist). -/
def rightNbr2 (S : Finset ℝ) (s : ℝ) : WithTop ℝ := topElim (rightNbr S s) ⊤ (fun y => rightNbr S y)

/-- `u(s, S)`: the utility of the candidate at `s ∈ S` in the (distinct-position) profile `S`;
it depends only on `s` and its two neighbours (PDF p. 5). -/
def utilSet (μ : Measure ℝ) (S : Finset ℝ) (s : ℝ) : ℝ :=
  utilTriple μ (leftNbr S s) s (rightNbr S s)

/-- `u_new(s, S) = u(s, S ∪ {s})` (Appendix, PDF p. 18). -/
def unew (μ : Measure ℝ) (S : Finset ℝ) (s : ℝ) : ℝ := utilSet μ (insert s S) s

/-- A strategy profile of `m` candidates at distinct positions of `Pc` (§1.3). -/
def IsProfile (Pc : Set ℝ) (m : ℕ) (S : Finset ℝ) : Prop := (↑S : Set ℝ) ⊆ Pc ∧ S.card = m

/-- `δ`-separation of a profile: `|sᵢ − sⱼ| ≥ δ` for `i ≠ j` (§1.3, PDF p. 4). -/
def IsSeparated (δ : ℝ) (S : Finset ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ S, x ≠ y → δ ≤ |x - y|

/-- Definition 1 (PDF p. 5): `S` is a pure Nash equilibrium if no candidate gains by moving to a
location `s' ∈ Pc \ S`: `u(sᵢ, S) ≥ u(s', S₋ᵢ ∪ {s'})`. -/
def IsPNE (μ : Measure ℝ) (Pc : Set ℝ) (S : Finset ℝ) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ Pc, s' ∉ S → utilSet μ (insert s' (S.erase s)) s' ≤ utilSet μ S s

/-- The `ϵ`-equilibrium (PDF p. 5, footnote 3): for every candidate `i` and every location
`s' ∈ Pc \ S` with `|s' − sⱼ| ≥ δ` for all `j ≠ i`, `u(s', S₋ᵢ ∪ {s'}) − u(sᵢ, S) ≤ ϵ`.
With `δ = 0` the separation condition is void (Sections 2 and 3). -/
def IsEpsEq (μ : Measure ℝ) (Pc : Set ℝ) (δ ε : ℝ) (S : Finset ℝ) : Prop :=
  ∀ s ∈ S, ∀ s' ∈ Pc, s' ∉ S → (∀ t ∈ S, t ≠ s → δ ≤ |s' - t|) →
    utilSet μ (insert s' (S.erase s)) s' - utilSet μ S s ≤ ε

/-- `z` lies strictly between `p` and `q` (possibly infinite ends). -/
def InOpen (p : WithBot ℝ) (q : WithTop ℝ) (z : ℝ) : Prop := p < (z : WithBot ℝ) ∧ (z : WithTop ℝ) < q

/-- `best-u(p, q) ≤ v` in `∀`-form (PDF p. 5): every new candidate at `z ∈ (p, q) ∩ Pc`, facing
candidates at `p` and `q` only, gets at most `v`.  (No value is assigned to an empty
`(p, q) ∩ Pc` or to an unattained supremum.) -/
def BestUBound (μ : Measure ℝ) (Pc : Set ℝ) (p : WithBot ℝ) (q : WithTop ℝ) (v : ℝ) : Prop :=
  ∀ z ∈ Pc, InOpen p q z → utilTriple μ p z q ≤ v

/-- `z ∈ best-r(p, q)`: `z ∈ (p, q) ∩ Pc` attains `best-u(p, q)`. -/
def IsBestResp (μ : Measure ℝ) (Pc : Set ℝ) (p : WithBot ℝ) (q : WithTop ℝ) (z : ℝ) : Prop :=
  z ∈ Pc ∧ InOpen p q z ∧ BestUBound μ Pc p q (utilTriple μ p z q)

/-- `V` (PDF p. 6): all utilities of a candidate in some profile `S ⊆ Pc` (any number of
candidates, as relaxed on PDF p. 5). -/
def Vset (μ : Measure ℝ) (Pc : Set ℝ) : Set ℝ :=
  {v | ∃ S : Finset ℝ, (↑S : Set ℝ) ⊆ Pc ∧ ∃ s ∈ S, v = utilSet μ S s}

/-- The candidate at a possibly-dummy left position as a finite set (`∅` for `−∞`). -/
def botSet (l : WithBot ℝ) : Finset ℝ := botElim l ∅ (fun a => {a})

/-- The finite candidate set of Section 2 (`Pc ⊆ ℤ₊`), as reals. -/
def PcR (Pc : Finset ℕ) : Finset ℝ := Pc.image (fun n : ℕ => (n : ℝ))

end HotellingEq


