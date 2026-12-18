-- Prove2me | Definitions.hex_fb.hex_cf.Def_HotellingEq_algorithm5
-- name    : HotellingEq_algorithm5
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:09:25.203409+00:00
-- url     : https://prove2.me/theorems/fbcfe150-c724-5df5-9ea6-56a764eef815
-- title:
--   Algorithms 4 and 5: the table-filling program (§2, App. A)
-- statement:
--   The table T(i, s_{i−1}, s_i, s_{i+1}, min-u, max-d) of Algorithms 4 and 5, filled downwards in i over positions Pc ∪ {±∞} and the value list V, as a program in the unit-cost model; condition C1 (validity, u(s_i) ≥ best-u(s_{i−1}, s_{i+1}), u(s_i) ≥ min-u ≥ max-d, max-d ≥ best-u of both adjacent gaps) and C2 (a next position and values min-u′ ≥ min-u ≥ max-d ≥ max-d′ with T(i+1, …) = 1); the ϵ-modified conditions C1′, C2′ of Appendix A.2; the final test of PDF 7; reading the profile off the table; and the Section 2 instantiation with an oracle for F(a, b). Readings: for i = m − 1 the next position is s_{m+1} = +∞; best-u over an empty set is 0 inside the program. arXiv:2412.12523v2, PDF pp. 7, 18, 20.
-- source:
--   arXiv:2412.12523v2, Algorithms 4-5

import Definitions.hex_de.hex_34.Def_HotellingEq_utilTriple
import Definitions.hex_5d.hex_c7.Def_HotellingEq_Counted

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open Counted

/-!
# Algorithms 4 and 5 (Section 2, Appendix A; PDF pp. 7, 18, 20)

The table `T(i, s_{i−1}, s_i, s_{i+1}, min-u, max-d) ∈ {0, 1}` is filled by downward recursion on
`i`.  Positions range over `Pc ∪ {−∞}` (left), `Pc` (middle), `Pc ∪ {+∞}` (right); `min-u`,
`max-d` over the value list `V`.  Layer `t` of `tables` is the table for `i = m − t`.

Readings (declared in the theorem items):
* a cell with `s_{i−1} < s_i < s_{i+1}` violated, or with `min-u < max-d` (`< max-d − ϵ` in the
  `ϵ`-version), is `0` (Appendix A.1, PDF p. 18);
* Algorithm 4 fills only cells with `s_{i+1} = s_{m+1} = +∞`; consequently, in C2 for `i = m − 1`
  the next position `s_{i+2} = s_{m+1}` is the dummy `+∞` (Algorithm 5 line 8 writes `Pc`, but
  the table entries `T(m, ·, ·, s_{m+1}, ·, ·)` are set only for `s_{m+1} = +∞`);
* `best-u` over an empty `(p, q) ∩ Pc` is `0` inside the program (utilities are `≥ 0`, so the
  conditions `max-d ≥ best-u` and `u ≥ best-u` then hold vacuously, as for an empty max).
-/

/-- One layer of the table, curried: `T(i, l, s, r, min-u, max-d)`. -/
abbrev Layer := WithBot ℝ → ℝ → WithTop ℝ → ℝ → ℝ → Bool

/-- Left positions `Pc ∪ {−∞}`. -/
def leftDom (P : List ℝ) : List (WithBot ℝ) := ⊥ :: P.map (fun x => (x : WithBot ℝ))

/-- Right positions `Pc ∪ {+∞}`. -/
def rightDom (P : List ℝ) : List (WithTop ℝ) := P.map (fun x => (x : WithTop ℝ)) ++ [⊤]

/-- All cells `(l, s, r, min-u, max-d)` of one layer. -/
def cellDom (P V : List ℝ) : List (WithBot ℝ × ℝ × WithTop ℝ × ℝ × ℝ) :=
  (leftDom P).flatMap fun l => P.flatMap fun s => (rightDom P).flatMap fun r =>
    V.flatMap fun mu => V.map fun md => (l, s, r, mu, md)

/-- All triples `(l, z, r)` with `l ∈ Pc ∪ {−∞}`, `z ∈ Pc`, `r ∈ Pc ∪ {+∞}`. -/
def tripleDom (P : List ℝ) : List (WithBot ℝ × ℝ × WithTop ℝ) :=
  (leftDom P).flatMap fun l => P.flatMap fun z => (rightDom P).map fun r => (l, z, r)

/-- The ingredients of one run of the table-filling program. -/
structure DPSpec where
  /-- Candidate positions (`Pc`, or `P̂c`). -/
  pos : List ℝ
  /-- Index list of `min-u` and `max-d`. -/
  vals : List ℝ
  /-- Validity of the cell and condition C1 (resp. C1′), paid for. -/
  cell : WithBot ℝ → ℝ → WithTop ℝ → ℝ → ℝ → Counted Bool
  /-- The value relation of condition C2 (resp. C2′) between `(min-u, max-d)` and
  `(min-u′, max-d′)`; its comparisons are charged by `stepCell`. -/
  link : ℝ → ℝ → ℝ → ℝ → Bool

/-- Read one stored cell. -/
def lookupLayer (L : Layer) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) :
    Counted Bool := ⟨L l s r mu md, 1⟩

/-- Base case (Algorithm 4): `T(m, s_{m−1}, s_m, +∞, ·, ·) = 1` iff the cell is valid and C1
holds; cells with a finite right neighbour are `0`. -/
def baseCell (D : DPSpec) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ) (mu md : ℝ) : Counted Bool := do
  let b ← D.cell l s r mu md
  charge 1
  pure (b && decide (r = ⊤))

/-- Next positions `s_{i+2}` in C2: `+∞` when `i + 1 = m` (`last = true`), else `Pc`. -/
def nextDom (D : DPSpec) (last : Bool) : List (WithTop ℝ) :=
  if last then [⊤] else D.pos.map (fun x => (x : WithTop ℝ))

/-- Inductive case (Algorithm 5, lines 5-11): `T(i, ·) = 1` iff C1 and C2, where C2 asks for
`s_{i+2} > s_{i+1}` and `min-u′, max-d′ ∈ V` related by `link` with `T(i+1, s_i, s_{i+1}, s_{i+2},
min-u′, max-d′) = 1` (read from the stored layer `nxt`). -/
def stepCell (D : DPSpec) (last : Bool) (nxt : Layer) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) : Counted Bool := do
  let c1 ← D.cell l s r mu md
  let c2 ← topElim r (pure false) (fun r' =>
    existsL (nextDom D last) fun t => existsL D.vals fun mu' => existsL D.vals fun md' => do
      let g ← ltTop r' t
      charge 3
      let v ← lookupLayer nxt (s : WithBot ℝ) r' t mu' md'
      pure (g && D.link mu md mu' md' && v))
  pure (c1 && c2)

/-- Store a filled layer as a curried function. -/
def curry5 (f : WithBot ℝ × ℝ × WithTop ℝ × ℝ × ℝ → Bool) : Layer :=
  fun l s r mu md => f (l, s, r, mu, md)

/-- The layers `0, …, t` of the table (layer `t` is the table for `i = m − t`), each filled
once over all cells and paid for. -/
def tables (D : DPSpec) (m : ℕ) : ℕ → Counted (ℕ → Layer)
  | 0 => do
      let L ← tabulate (cellDom D.pos D.vals)
        (fun c => baseCell D c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
      pure (fun _ => curry5 L)
  | t + 1 => do
      let prev ← tables D m t
      let L ← tabulate (cellDom D.pos D.vals)
        (fun c => stepCell D (decide (t = 0)) (prev t) c.1 c.2.1 c.2.2.1 c.2.2.2.1 c.2.2.2.2)
      pure (fun t' => if t' = t + 1 then curry5 L else prev t')

/-- The table `T(i, ·)` for `i ∈ [m]`, as computed by the program. -/
def table (D : DPSpec) (m i : ℕ) : Layer := (tables D m (m - 1)).val (m - i)

/-- Start cells `(s₁, s₂, min-u, max-d)` of the final test. -/
def startDom (D : DPSpec) : List (ℝ × WithTop ℝ × ℝ × ℝ) :=
  D.pos.flatMap fun s1 => (rightDom D.pos).flatMap fun s2 =>
    D.vals.flatMap fun mu => D.vals.map fun md => (s1, s2, mu, md)

/-- Fill the table and report an equilibrium iff `T(1, s₀ = −∞, s₁, s₂, min-u, max-d) = 1` for
some `s₁, s₂, min-u, max-d` (PDF p. 7). -/
def finalTest (D : DPSpec) (m : ℕ) : Counted Bool := do
  let tb ← tables D m (m - 1)
  existsL (startDom D) fun c => lookupLayer (tb (m - 1)) ⊥ c.1 c.2.1 c.2.2.1 c.2.2.2

/-- Recover positions `s_i, s_{i+1}, …, s_m` from a cell with `T(i, l, s, r, ·, ·) = 1` by
following C2 (first witness in list order); `fuel` bounds the number of steps. -/
def traceback (D : DPSpec) (m : ℕ) (tb : ℕ → Layer) :
    ℕ → ℕ → ℝ → WithTop ℝ → ℝ → ℝ → Counted (List ℝ)
  | 0, _, s, _, _, _ => pure [s]
  | fuel + 1, i, s, r, mu, md =>
    if m ≤ i then pure [s] else
    topElim r (pure [s]) (fun r' => do
      let cands := (nextDom D (decide (i + 1 = m))).flatMap fun t =>
        D.vals.flatMap fun mu' => D.vals.map fun md' => (t, mu', md')
      let o ← findL cands (fun c => do
        let g ← ltTop r' c.1
        charge 3
        let v ← lookupLayer (tb (m - (i + 1))) (s : WithBot ℝ) r' c.1 c.2.1 c.2.2
        pure (g && D.link mu md c.2.1 c.2.2 && v))
      match o with
      | none => pure [s]
      | some c => do
          let rest ← traceback D m tb fuel (i + 1) r' c.1 c.2.1 c.2.2
          pure (s :: rest))

/-- Fill the table and, if the final test succeeds, output the profile `(s₁, …, s_m)` found by
following the table ("decides and finds", PDF p. 19); `none` otherwise. -/
def solveDP (D : DPSpec) (m : ℕ) : Counted (Option (List ℝ)) := do
  let tb ← tables D m (m - 1)
  let o ← findL (startDom D) fun c => lookupLayer (tb (m - 1)) ⊥ c.1 c.2.1 c.2.2.1 c.2.2.2
  match o with
  | none => pure none
  | some c => do
      let L ← traceback D m tb m 1 c.1 c.2.1 c.2.2.1 c.2.2.2
      pure (some L)

/-! ## Conditions C1, C2 and C1′, C2′ -/

/-- Validity and condition C1 (Algorithms 4-5, lines 3 and 7): `s_{i−1} < s_i < s_{i+1}`,
`min-u ≥ max-d`, `u(s_i, S′) ≥ best-u(s_{i−1}, s_{i+1})`, `u(s_i, S′) ≥ min-u`,
`max-d ≥ best-u(s_{i−1}, s_i)`, `max-d ≥ best-u(s_i, s_{i+1})`, `S′ = {s_{i−1}, s_i, s_{i+1}}`. -/
def cellC1 (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ)
    (bestU : WithBot ℝ → WithTop ℝ → Counted ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) : Counted Bool := do
  let a ← ltBot l s
  let b ← ltTop s r
  let v ← le md mu
  let u ← util l s r
  let bu ← bestU l r
  let bl ← bestU l (s : WithTop ℝ)
  let br ← bestU (s : WithBot ℝ) r
  let c1 ← le bu u
  let c2 ← le mu u
  let c3 ← le bl md
  let c4 ← le br md
  pure (a && b && v && c1 && c2 && c3 && c4)

/-- The value relation of C2: `min-u′ ≥ min-u ≥ max-d ≥ max-d′`. -/
def linkC2 (mu md mu' md' : ℝ) : Bool := decide (mu ≤ mu' ∧ md ≤ mu ∧ md' ≤ md)

/-- Validity and condition C1′ (Appendix A.2, PDF p. 20): `s_{i−1} < s_i < s_{i+1}`,
`u(s_i, S′) ≥ best-u(s_{i−1}, s_{i+1}) − ϵ`, `u(s_i, S′) ≥ min-u ≥ max-d − ϵ`,
`max-d ≥ max{best-u(s_{i−1}, s_i), best-u(s_i, s_{i+1})}`. -/
def cellC1' (ε : ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ)
    (bestU : WithBot ℝ → WithTop ℝ → Counted ℝ) (l : WithBot ℝ) (s : ℝ) (r : WithTop ℝ)
    (mu md : ℝ) : Counted Bool := do
  let a ← ltBot l s
  let b ← ltTop s r
  let mdε ← sub md ε
  let v ← le mdε mu
  let u ← util l s r
  let bu ← bestU l r
  let buε ← sub bu ε
  let bl ← bestU l (s : WithTop ℝ)
  let br ← bestU (s : WithBot ℝ) r
  let c1 ← le buε u
  let c2 ← le mu u
  let c3 ← le bl md
  let c4 ← le br md
  pure (a && b && v && c1 && c2 && c3 && c4)

/-- The value relation of C2′: `min-u′ ≥ min-u ≥ max-d − ϵ ≥ max-d′ − ϵ`. -/
def linkC2' (ε : ℝ) (mu md mu' md' : ℝ) : Bool :=
  decide (mu ≤ mu' ∧ md - ε ≤ mu ∧ md' - ε ≤ md - ε)

/-! ## Section 2: oracle access to `F(a, b)` -/

/-- The Section 2 oracle: one query returns `F(a, b)`. -/
def queryF (F : ℝ → ℝ → ℝ) (a b : ℝ) : Counted ℝ := query (fun p : ℝ × ℝ => F p.1 p.2) (a, b)

/-- The oracle answering `F(a, b) = μ [a, b]` for the voter measure `μ`. -/
def massOracle (μ : MeasureTheory.Measure ℝ) : ℝ → ℝ → ℝ := fun a b => Fab μ a b

/-- `u(z, {l, z, r})` computed with oracle queries (PDF p. 5): an unbounded side is integrated from
`0` (resp. up to `R`), the voters lying in `[0, R]`. -/
def utilC (Fq : ℝ → ℝ → Counted ℝ) (R : ℝ) (l : WithBot ℝ) (z : ℝ) (r : WithTop ℝ) :
    Counted ℝ := do
  let lo ← botElim l (pure (none : Option ℝ)) (fun x => do
    let s ← add x z
    let a ← div s 2
    pure (some a))
  let hi ← topElim r (pure (none : Option ℝ)) (fun y => do
    let s ← add z y
    let b ← div s 2
    pure (some b))
  let mass ← Fq (lo.getD 0) (hi.getD R)
  let ta ← match lo with
    | none => pure 0
    | some a => do
        let w ← Fq a a
        div w 2
  let tb ← match hi with
    | none => pure 0
    | some b => do
        let w ← Fq b b
        div w 2
  let x ← sub mass ta
  sub x tb

/-- `best-u(p, q)` by enumeration of `(p, q) ∩ Pc` (`0` if empty). -/
def bestUC (P : List ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ) (p : WithBot ℝ)
    (q : WithTop ℝ) : Counted ℝ :=
  maxL 0 P (fun z => do
    let a ← ltBot p z
    let b ← ltTop z q
    if a && b then util p z q else pure 0)

/-- The value list `V` (Proposition 2): `u(z, {l, z, r})` for every `l < z < r`,
`l ∈ Pc ∪ {−∞}`, `z ∈ Pc`, `r ∈ Pc ∪ {+∞}`. -/
def valsC (P : List ℝ) (util : WithBot ℝ → ℝ → WithTop ℝ → Counted ℝ) : Counted (List ℝ) := do
  let L ← mapL (tripleDom P) (fun c => do
    let a ← ltBot c.1 c.2.1
    let b ← ltTop c.2.1 c.2.2
    if a && b then do
      let u ← util c.1 c.2.1 c.2.2
      pure [u]
    else pure [])
  pure L.flatten

/-- `Pc` as the sorted list of reals given to the program. -/
def sortedPc (Pc : Finset ℕ) : List ℝ := (Pc.sort (· ≤ ·)).map (fun n : ℕ => (n : ℝ))

/-- The Section 2 specification of Algorithm 5 with value list `V`. -/
def spec5 (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (V : List ℝ) : DPSpec where
  pos := sortedPc Pc
  vals := V
  cell := cellC1 (utilC (queryF F) R) (bestUC (sortedPc Pc) (utilC (queryF F) R))
  link := linkC2

/-- The Section 2 specification of the `ϵ`-modified Algorithm 5 (C1′, C2′). -/
def spec5Eps (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (ε : ℝ) (V : List ℝ) : DPSpec where
  pos := sortedPc Pc
  vals := V
  cell := cellC1' ε (utilC (queryF F) R) (bestUC (sortedPc Pc) (utilC (queryF F) R))
  link := linkC2' ε

/-- The value list of Section 2, computed with the oracle. -/
def vals5 (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) : Counted (List ℝ) :=
  valsC (sortedPc Pc) (utilC (queryF F) R)

/-- **Algorithm 5** (Discrete-PNE(Pc, m), PDF pp. 7, 18): compute `V`, fill the table by
Algorithms 4 and 5 (conditions C1, C2), and answer the final test. -/
def algorithm5 (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (m : ℕ) : Counted Bool := do
  let V ← vals5 Pc R F
  finalTest (spec5 Pc R F V) m

/-- The table `T(i, ·)` filled by Algorithm 5 on `(Pc, m)` with oracle `F`. -/
def table5 (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (m i : ℕ) : Layer :=
  table (spec5 Pc R F (vals5 Pc R F).val) m i

/-- **Algorithm 5 with modified conditions** C1′, C2′ (Appendix A.2, PDF p. 20). -/
def algorithm5Eps (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (ε : ℝ) (m : ℕ) : Counted Bool := do
  let V ← vals5 Pc R F
  finalTest (spec5Eps Pc R F ε V) m

/-- The table filled by the `ϵ`-modified Algorithm 5. -/
def table5Eps (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (ε : ℝ) (m i : ℕ) : Layer :=
  table (spec5Eps Pc R F ε (vals5 Pc R F).val) m i

end HotellingEq


