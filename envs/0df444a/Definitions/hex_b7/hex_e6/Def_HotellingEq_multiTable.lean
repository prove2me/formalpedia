-- Prove2me | Definitions.hex_b7.hex_e6.Def_HotellingEq_multiTable
-- name    : HotellingEq_multiTable
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:27.092272+00:00
-- url     : https://prove2.me/theorems/b7e61dce-d8f3-543f-ba27-f9e90ea54528
-- title:
--   The dynamic program of Appendix D.2.1 and Property 1
-- statement:
--   Cells η = (∆, s_{i−2}, …, s_{i+2}, λ_{i−2}, …, λ_{i+2}, min-u, max-d); validity of a cell (increasing locations, dummies at the ends with multiplicity 0, total at most m); Property 1 (positions after s_{i+2} with multiplicities summing to ∆ such that every candidate from s_i on is locally optimal, min-u ≥ max-d, min-u bounds their utilities and max-d bounds every new candidate from s_{i−1} on); the program filling the table in increasing ∆ by the base case and conditions (i)-(iii), with a slack ϵ (0 for D.2.1, the D.5 conditions otherwise); start cells; following the table. arXiv:2412.12523v2, PDF pp. 32-34, 38.
-- source:
--   arXiv:2412.12523v2, Appendix D.2.1

import Definitions.hex_fb.hex_cf.Def_HotellingEq_algorithm5
import Definitions.hex_40.hex_6b.Def_HotellingEq_utilMulti

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open Counted Classical

/-!
# Appendix D.2.1: the dynamic program for several candidates per location (PDF pp. 32-34, 38)

A cell is `η = (∆, s_{i−2}, s_{i−1}, s_i, s_{i+1}, s_{i+2}, λ_{i−2}, …, λ_{i+2}, min-u, max-d)`; we
store `∆` separately and the other twelve entries in `MKey`.  Dummy locations (`−∞` on the left,
`+∞` on the right) carry multiplicity `0`.  `∆` is the number of candidates located after
`s_{i+2}`.

The table is defined with a slack `ϵ`: `ϵ = 0` gives the conditions printed in D.2.1 (exact
equilibria), a positive slack the conditions printed in D.5 (`ϵ`-equilibria; the base case is the
`ϵ`-analogue of Property 1, by the same reading).
-/

/-- The twelve entries of a cell besides `∆`. -/
structure MKey where
  s2 : WithBot ℝ
  s1 : WithBot ℝ
  s0 : ℝ
  t1 : WithTop ℝ
  t2 : WithTop ℝ
  l2 : ℕ
  l1 : ℕ
  l0 : ℕ
  r1 : ℕ
  r2 : ℕ
  mu : ℝ
  md : ℝ

/-- One layer (fixed `∆`) of the table. -/
abbrev MLayer := MKey → Bool

/-- The real locations of the window `s_{i−2}, …, s_{i+2}` with their multiplicities, in order. -/
def MKey.window (η : MKey) : List (ℝ × ℕ) :=
  botElim η.s2 [] (fun x => [(x, η.l2)]) ++ botElim η.s1 [] (fun x => [(x, η.l1)]) ++
    [(η.s0, η.l0)] ++ topElim η.t1 [] (fun x => [(x, η.r1)]) ++ topElim η.t2 [] (fun x => [(x, η.r2)])

/-- The profile with the given locations and multiplicities. -/
def listToProfile (L : List (ℝ × ℕ)) : ℝ →₀ ℕ := (L.map fun e => Finsupp.single e.1 e.2).sum

/-- A cell the algorithm iterates over (PDF p. 33): the locations are increasing (dummies only at
the two ends), a real location has a positive multiplicity and a dummy multiplicity `0`, the
multiplicities of the window and `∆` sum to at most `m`, and `∆ = 0` when `s_{i+2} = +∞`. -/
def MKey.Valid (m d : ℕ) (η : MKey) : Prop :=
  (η.s1 = ⊥ → η.s2 = ⊥) ∧ (∀ a b : ℝ, η.s2 = (a : WithBot ℝ) → η.s1 = (b : WithBot ℝ) → a < b) ∧
  η.s1 < (η.s0 : WithBot ℝ) ∧ (η.s0 : WithTop ℝ) < η.t1 ∧
  (η.t1 = ⊤ → η.t2 = ⊤) ∧ (∀ a b : ℝ, η.t1 = (a : WithTop ℝ) → η.t2 = (b : WithTop ℝ) → a < b) ∧
  (η.s2 = ⊥ ↔ η.l2 = 0) ∧ (η.s1 = ⊥ ↔ η.l1 = 0) ∧ 1 ≤ η.l0 ∧ (η.t1 = ⊤ ↔ η.r1 = 0) ∧
  (η.t2 = ⊤ ↔ η.r2 = 0) ∧ η.l2 + η.l1 + η.l0 + η.r1 + η.r2 + d ≤ m ∧ (η.t2 = ⊤ → d = 0)

/-- **Property 1** (PDF p. 32) for the cell `(∆, η)`, with the number of further candidates fixed
to `∆`: the cell is valid and there are locations `s_{i+3} < ⋯ < s_k` in `Pc` right of `s_{i+2}`
with positive multiplicities summing to `∆` (the profile `τ`) such that, for
`Ψ′ = (s_{i−2}, …, s_k; λ_{i−2}, …, λ_k)`: (i) every candidate at a location `s_j`, `j ≥ i`, has no
better location in `Pc ∩ [s_{j−1}, s_{j+1}]`; (ii) `min-u ≥ max-d`, `min-u ≤ u(s_j, Ψ′)` for
`j ≥ i`, and `max-d ≥ u_new(s′, Ψ′)` for every `s′ ∈ Pc ∩ [s_{i−1}, +∞)`. -/
def Property1 (μ : MeasureTheory.Measure ℝ) (Pc : Set ℝ) (m d : ℕ) (η : MKey) : Prop :=
  η.Valid m d ∧ ∃ τ : ℝ →₀ ℕ, (↑τ.support : Set ℝ) ⊆ Pc ∧
    (∀ y ∈ τ.support, η.t2 < (y : WithTop ℝ)) ∧ (τ.sum fun _ n => n) = d ∧
    (∀ x ∈ (listToProfile η.window + τ).support, η.s0 ≤ x → ∀ s ∈ Pc,
        leftNbr (listToProfile η.window + τ).support x ≤ (s : WithBot ℝ) →
        (s : WithTop ℝ) ≤ rightNbr (listToProfile η.window + τ).support x →
        unewM μ (remCand (listToProfile η.window + τ) x) s ≤
          utilMulti μ (listToProfile η.window + τ) x) ∧
    η.md ≤ η.mu ∧
    (∀ x ∈ (listToProfile η.window + τ).support, η.s0 ≤ x →
        η.mu ≤ utilMulti μ (listToProfile η.window + τ) x) ∧
    (∀ s ∈ Pc, η.s1 ≤ (s : WithBot ℝ) → unewM μ (listToProfile η.window + τ) s ≤ η.md)

/-! ## The program -/

/-- `∀ a ∈ l, p a` by a full loop. -/
def allL {α : Type} : List α → (α → Counted Bool) → Counted Bool
  | [], _ => pure true
  | a :: l, p => do
      let b ← p a
      let c ← allL l p
      pure (b && c)

/-- Validity of a cell: a fixed number (`16`) of comparisons. -/
def validC (m d : ℕ) (η : MKey) : Counted Bool := do
  charge 16
  pure (decide (η.Valid m d))

/-- Neighbours of `x` in a sorted window. -/
def nbrsW (W : List (ℝ × ℕ)) (x : ℝ) : Counted (Option (ℝ × ℕ) × Option (ℝ × ℕ)) := do
  let lefts ← filterL W (fun e => lt e.1 x)
  let rights ← filterL W (fun e => lt x e.1)
  pure (lefts.getLast?, rights.head?)

/-- `u(x, Ψ)` for a window `Ψ` given as a sorted list of (location, multiplicity), with
oracle `Fq` (PDF p. 31). -/
def mUtilC (Fq : ℝ → ℝ → Counted ℝ) (R : ℝ) (W : List (ℝ × ℕ)) (x : ℝ) : Counted ℝ := do
  let nb ← nbrsW W x
  let owns ← filterL W (fun e => eq e.1 x)
  let lx : ℝ := (owns.map (fun e => (e.2 : ℝ))).sum
  let lo ← match nb.1 with
    | none => pure (none : Option (ℝ × ℝ))
    | some e => do
        let s ← add e.1 x
        let a ← div s 2
        pure (some (a, (e.2 : ℝ)))
  let hi ← match nb.2 with
    | none => pure (none : Option (ℝ × ℝ))
    | some e => do
        let s ← add x e.1
        let b ← div s 2
        pure (some (b, (e.2 : ℝ)))
  let mass ← Fq ((lo.map Prod.fst).getD 0) ((hi.map Prod.fst).getD R)
  let ta ← match lo with
    | none => pure 0
    | some al => do
        let w ← Fq al.1 al.1
        let num ← mul al.2 w
        let den ← add al.2 lx
        div num den
  let tb ← match hi with
    | none => pure 0
    | some bl => do
        let w ← Fq bl.1 bl.1
        let num ← mul bl.2 w
        let den ← add lx bl.2
        div num den
  let y ← sub mass ta
  let z ← sub y tb
  div z lx

/-- `Ψ + s` on a sorted window. -/
def addW : List (ℝ × ℕ) → ℝ → Counted (List (ℝ × ℕ))
  | [], s => pure [(s, 1)]
  | e :: W, s => do
      let b ← eq e.1 s
      if b then pure ((e.1, e.2 + 1) :: W) else do
        let c ← lt s e.1
        if c then pure ((s, 1) :: e :: W) else do
          let r ← addW W s
          pure (e :: r)

/-- `Ψ − x` on a sorted window. -/
def remW : List (ℝ × ℕ) → ℝ → Counted (List (ℝ × ℕ))
  | [], _ => pure []
  | e :: W, x => do
      let b ← eq e.1 x
      if b then pure (if e.2 ≤ 1 then W else (e.1, e.2 - 1) :: W) else do
        let r ← remW W x
        pure (e :: r)

/-- `max {u_new(s′, Ψ) | s′ ∈ Pc, lo ≤ s′, s′ ≤ hi (or s′ < hi if not `closedHi`)}`
(`0` if empty; utilities are `≥ 0`). -/
def maxDevC (P : List ℝ) (Fq : ℝ → ℝ → Counted ℝ) (R : ℝ) (W : List (ℝ × ℕ)) (lo : WithBot ℝ)
    (hi : WithTop ℝ) (closedHi : Bool) : Counted ℝ :=
  maxL 0 P (fun s => do
    let a : Bool ← ⟨decide (lo ≤ (s : WithBot ℝ)), 1⟩
    let b : Bool ← ⟨if closedHi then decide ((s : WithTop ℝ) ≤ hi) else decide ((s : WithTop ℝ) < hi), 1⟩
    if a && b then do
      let W' ← addW W s
      mUtilC Fq R W' s
    else pure 0)

/-- Neighbour of `x` in a window as a possibly-dummy left / right point. -/
def nbrBounds (W : List (ℝ × ℕ)) (x : ℝ) : Counted (WithBot ℝ × WithTop ℝ) := do
  let nb ← nbrsW W x
  pure (((nb.1.map Prod.fst : Option ℝ) : WithBot ℝ), ((nb.2.map Prod.fst : Option ℝ) : WithTop ℝ))

/-- The value relation of (iii): `min-u′ ≥ min-u ≥ max-d − ϵ ≥ max-d′ − ϵ`. -/
def linkM (ε mu md mu' md' : ℝ) : Bool := decide (mu ≤ mu' ∧ md - ε ≤ mu ∧ md' - ε ≤ md - ε)

/-- Base case `∆ = 0` (PDF p. 33): Property 1's conditions for the window alone (with slack `ϵ`). -/
def mBaseCell (P : List ℝ) (Fq : ℝ → ℝ → Counted ℝ) (R ε : ℝ) (m : ℕ) (η : MKey) :
    Counted Bool := do
  let v ← validC m 0 η
  let W := η.window
  let mdε ← sub η.md ε
  let ok0 ← le mdε η.mu
  let xs : List ℝ := [η.s0] ++ topElim η.t1 [] (fun x => [x]) ++ topElim η.t2 [] (fun x => [x])
  let c1 ← allL xs (fun x => do
    let u ← mUtilC Fq R W x
    let W' ← remW W x
    let bd ← nbrBounds W x
    let dv ← maxDevC P Fq R W' bd.1 bd.2 true
    let dvε ← sub dv ε
    let a ← le dvε u
    let b ← le η.mu u
    pure (a && b))
  let dm ← maxDevC P Fq R W η.s1 ⊤ true
  let c2 ← le dm η.md
  pure (v && ok0 && c1 && c2)

/-- Inductive case `∆ > 0` (PDF p. 33; with slack `ϵ`, PDF p. 38): (i) `u(s_i, Ψ_i) ≥
max_{s′ ∈ Pc ∩ [s_{i−1}, s_{i+1}]} u_new(s′, Ψ_i − s_i) − ϵ`; (ii) `min-u ≤ u(s_i, Ψ_i)` and
`max-d ≥ max_{s′ ∈ Pc ∩ [s_{i−1}, s_{i+2})} u_new(s′, Ψ_i)`; (iii) some `s_{i+3} > s_{i+2}` in `Pc`,
`∆ ≥ λ_{i+3} > 0`, `min-u′, max-d′ ∈ V` related by `linkM` with
`T(∆ − λ_{i+3}, s_{i−1}, …, s_{i+3}, λ_{i−1}, …, λ_{i+3}, min-u′, max-d′) = 1`. -/
def mStepCell (P V : List ℝ) (Fq : ℝ → ℝ → Counted ℝ) (R ε : ℝ) (m d : ℕ)
    (prev : ℕ → MLayer) (η : MKey) : Counted Bool := do
  let v ← validC m d η
  let W := η.window
  let mdε ← sub η.md ε
  let ok0 ← le mdε η.mu
  let u ← mUtilC Fq R W η.s0
  let W' ← remW W η.s0
  let dv ← maxDevC P Fq R W' η.s1 η.t1 true
  let dvε ← sub dv ε
  let c1 ← le dvε u
  let c2a ← le η.mu u
  let dm ← maxDevC P Fq R W η.s1 η.t2 false
  let c2b ← le dm η.md
  let c3 ← topElim η.t1 (pure false) (fun t1r => topElim η.t2 (pure false) (fun t2r =>
    existsL P fun s3 => existsL (List.range' 1 d) fun lam => existsL V fun mu' =>
      existsL V fun md' => do
        let g ← lt t2r s3
        charge 3
        let t ← lookup (prev (d - lam))
          ⟨η.s1, (η.s0 : WithBot ℝ), t1r, (t2r : WithTop ℝ), (s3 : WithTop ℝ),
            η.l1, η.l0, η.r1, η.r2, lam, mu', md'⟩
        pure (g && linkM ε η.mu η.md mu' md' && t)))
  pure (v && ok0 && c1 && c2a && c2b && c3)

/-- All keys over positions `P`, multiplicities `0, …, m`, values `V`. -/
def keyDom (P V : List ℝ) (m : ℕ) : List MKey :=
  (leftDom P).flatMap fun s2 => (leftDom P).flatMap fun s1 => P.flatMap fun s0 =>
  (rightDom P).flatMap fun t1 => (rightDom P).flatMap fun t2 =>
  (List.range (m + 1)).flatMap fun l2 => (List.range (m + 1)).flatMap fun l1 =>
  (List.range (m + 1)).flatMap fun l0 => (List.range (m + 1)).flatMap fun r1 =>
  (List.range (m + 1)).flatMap fun r2 => V.flatMap fun mu => V.map fun md =>
    ⟨s2, s1, s0, t1, t2, l2, l1, l0, r1, r2, mu, md⟩

/-- The layers `∆ = 0, …, t`, filled in increasing `∆` (each cell once, paid for). -/
def mtables (P V : List ℝ) (Fq : ℝ → ℝ → Counted ℝ) (R ε : ℝ) (m : ℕ) :
    ℕ → Counted (ℕ → MLayer)
  | 0 => do
      let L ← tabulate (keyDom P V m) (mBaseCell P Fq R ε m)
      pure (fun _ => L)
  | d + 1 => do
      let prev ← mtables P V Fq R ε m d
      let L ← tabulate (keyDom P V m) (mStepCell P V Fq R ε m (d + 1) prev)
      pure (fun d' => if d' = d + 1 then L else prev d')

/-- The value list of Proposition 6: `u(x, Ψ)` for every window `(l, x, r)` with multiplicities
`λ_l, λ_x ≥ 1, λ_r` (`0` exactly at a dummy) of total at most `m`. -/
def mValsC (P : List ℝ) (Fq : ℝ → ℝ → Counted ℝ) (R : ℝ) (m : ℕ) : Counted (List ℝ) := do
  let L ← mapL ((tripleDom P).flatMap fun c => (List.range (m + 1)).flatMap fun ll =>
      (List.range' 1 m).flatMap fun lx => (List.range (m + 1)).map fun lr => (c, ll, lx, lr))
    (fun q => do
      let a ← ltBot q.1.1 q.1.2.1
      let b ← ltTop q.1.2.1 q.1.2.2
      charge 4
      if a && b && decide ((q.1.1 = ⊥ ↔ q.2.1 = 0) ∧ (q.1.2.2 = ⊤ ↔ q.2.2.2 = 0) ∧
          q.2.1 + q.2.2.1 + q.2.2.2 ≤ m) then do
        let W : List (ℝ × ℕ) := botElim q.1.1 [] (fun x => [(x, q.2.1)]) ++ [(q.1.2.1, q.2.2.1)] ++
          topElim q.1.2.2 [] (fun x => [(x, q.2.2.2)])
        let u ← mUtilC Fq R W q.1.2.1
        pure [u]
      else pure [])
  pure L.flatten

/-- The start cells `η′ = (m − λ₁ − λ₂ − λ₃, −∞, −∞, s₁, s₂, s₃, 0, 0, λ₁, λ₂, λ₃, min-u, max-d)`
(only those with `λ₁ + λ₂ + λ₃ ≤ m`: a negative `∆` is a `0` cell). -/
def startKey (s1 : ℝ) (s2 s3 : WithTop ℝ) (l1 l2 l3 : ℕ) (mu md : ℝ) : MKey :=
  ⟨⊥, ⊥, s1, s2, s3, 0, 0, l1, l2, l3, mu, md⟩

/-- All start cells over `P` and `V`, with their `∆`. -/
def startDomM (P V : List ℝ) (m : ℕ) : List (ℕ × MKey) :=
  P.flatMap fun s1 => (rightDom P).flatMap fun s2 => (rightDom P).flatMap fun s3 =>
  (List.range (m + 1)).flatMap fun l1 => (List.range (m + 1)).flatMap fun l2 =>
  (List.range (m + 1)).flatMap fun l3 => V.flatMap fun mu => V.flatMap fun md =>
    if l1 + l2 + l3 ≤ m then [(m - (l1 + l2 + l3), startKey s1 s2 s3 l1 l2 l3 mu md)] else []

/-- Follow (iii) from a cell with `T = 1` and collect the locations with their multiplicities. -/
def mTrace (P V : List ℝ) (ε : ℝ) (tb : ℕ → MLayer) : ℕ → ℕ → MKey → Counted (List (ℝ × ℕ))
  | 0, _, η => pure [(η.s0, η.l0)]
  | fuel + 1, d, η =>
    if d = 0 then
      pure ([(η.s0, η.l0)] ++ topElim η.t1 [] (fun x => [(x, η.r1)]) ++
        topElim η.t2 [] (fun x => [(x, η.r2)]))
    else
    topElim η.t1 (pure [(η.s0, η.l0)]) (fun t1r => topElim η.t2 (pure [(η.s0, η.l0)]) (fun t2r => do
      let cands := P.flatMap fun s3 => (List.range' 1 d).flatMap fun lam =>
        V.flatMap fun mu' => V.map fun md' => (s3, lam, mu', md')
      let o ← findL cands (fun c => do
        let g ← lt t2r c.1
        charge 3
        let t ← lookup (tb (d - c.2.1))
          ⟨η.s1, (η.s0 : WithBot ℝ), t1r, (t2r : WithTop ℝ), (c.1 : WithTop ℝ),
            η.l1, η.l0, η.r1, η.r2, c.2.1, c.2.2.1, c.2.2.2⟩
        pure (g && linkM ε η.mu η.md c.2.2.1 c.2.2.2 && t))
      match o with
      | none => pure [(η.s0, η.l0)]
      | some c => do
          let rest ← mTrace P V ε tb fuel (d - c.2.1)
            ⟨η.s1, (η.s0 : WithBot ℝ), t1r, (t2r : WithTop ℝ), (c.1 : WithTop ℝ),
              η.l1, η.l0, η.r1, η.r2, c.2.1, c.2.2.1, c.2.2.2⟩
          pure ((η.s0, η.l0) :: rest)))

/-! ## Appendix D.2 instance: finite `Pc ⊆ ℤ₊`, oracle `F(a, b)` -/

/-- The value list of D.2.1 for `(Pc, m)` with oracle `F`. -/
def mvals5 (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (m : ℕ) : Counted (List ℝ) :=
  mValsC (sortedPc Pc) (queryF F) R m

/-- The D.2.1 table `T(∆, η)` (exact conditions, slack `0`) computed for `(Pc, m)` with oracle `F`. -/
def multiTable (Pc : Finset ℕ) (R : ℝ) (F : ℝ → ℝ → ℝ) (m : ℕ) (d : ℕ) (η : MKey) : Bool :=
  (mtables (sortedPc Pc) (mvals5 Pc R F m).val (queryF F) R 0 m m).val d η

end HotellingEq


