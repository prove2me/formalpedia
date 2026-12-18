-- Prove2me | Definitions.hex_c9.hex_c5.Def_HotellingEq_shiftRight
-- name    : HotellingEq_shiftRight
-- status  : Definition
-- author  : @Iris Ye
-- created : 2026-12-17T21:11:23.339328+00:00
-- url     : https://prove2.me/theorems/c9c56c7e-8c77-5cc5-bfb6-6f5f80509900
-- title:
--   Algorithms 1 (Shift-Right), 2 (Shift-Left) and 3 (χ-shifting)
-- statement:
--   Algorithms 1, 2 and 3 as explicit state machines on a profile s : ℕ → ℝ (candidate j at s j): Algorithm 1's passes with the first candidate outside bit(i − 1), x = nextBit, ϵ = 2^{−i} and its three branches; Algorithm 2's while loop with z = max of B₂(s_{j+1}) ∪ B₂(s_{j+2}) in [x − ϵ, s_j], Null as an empty max; Algorithm 3's per-index shift to x − 2i/2^m. Also sorted profiles in [0, R] and Section 3 equilibrium profiles. The pinned readings of the printed lines are listed in the module. arXiv:2412.12523v2, PDF pp. 11-13, 36.
-- source:
--   arXiv:2412.12523v2, Algorithms 1-3

import Definitions.hex_63.hex_22.Def_HotellingEq_IntInstance

set_option autoImplicit false

noncomputable section

namespace HotellingEq

open Classical

/-!
# Algorithms 1 (Shift-Right), 2 (Shift-Left) and 3 (χ-shifting) (PDF pp. 11-13, 36)

A profile is stored as `s : ℕ → ℝ`, candidate `j ∈ {1, …, m}` at `s j` (values at other indices
are never used as positions).  The algorithms are explicit state machines.

Pinned readings (declared in the theorem items):
* `min({y ∈ bit(i − 1) | y > s})` is `nextBit (i − 1) s = (⌊s·2^{i−1}⌋ + 1)/2^{i−1}`, the least
  element of `2^{−(i−1)} ℤ` above `s` (it lies in `[0, R]` whenever `0 ≤ s < R`);
* Algorithm 1 line 7 "`s_k ≤ s_{k+1} ≤ x − ϵ`" requires `k < m` (`s_{m+1} = +∞`); line 8 sets
  `s_{k+1} := x − ϵ/2` and then `s_k := x − ϵ`; the counter `i` is incremented after every pass,
  including a pass that calls Shift-Left;
* in Algorithm 2 line 3, the max over an empty set is `Null`, `B₂(s_{j+1})`, `B₂(s_{j+2})` are empty
  when the index exceeds `m`; when `z` lies in both sets the branch of line 10 is taken; at line 5
  `s_{j−1} = s₀ = −∞` when `j = 1` (so line 8 applies);
* Algorithm 2 runs at most `m + 1` while-iterations (`j` increases at each non-final iteration and
  `z = Null` once `j ≥ m`); the fuel is only a termination device.
-/

/-- The profile `{s₁, …, s_m}` as a finite set. -/
def profileOf (m : ℕ) (s : ℕ → ℝ) : Finset ℝ := (Finset.Icc 1 m).image s

/-- `s₁ < ⋯ < s_m`, all in `[0, R]`. -/
def IsSortedIn (R : ℝ) (m : ℕ) (s : ℕ → ℝ) : Prop :=
  StrictMonoOn s (Set.Icc 1 m) ∧ ∀ j ∈ Finset.Icc 1 m, s j ∈ Set.Icc 0 R

/-- `s_j` as a possibly-dummy left position (`s₀ = −∞`). -/
def sBot (s : ℕ → ℝ) (j : ℕ) : WithBot ℝ := if 1 ≤ j then ((s j : ℝ) : WithBot ℝ) else ⊥

/-- `s_j` as a possibly-dummy right position (`s_j = +∞` for `j > m`). -/
def sTop (m : ℕ) (s : ℕ → ℝ) (j : ℕ) : WithTop ℝ := if j ≤ m then ((s j : ℝ) : WithTop ℝ) else ⊤

/-- `s` is a Section 3 equilibrium profile: `m` sorted distinct points of `[0, R]` forming a PNE
(Definition 1 with `Pc = [0, R]`). -/
def IsSortedPNE (I : IntInstance) (m : ℕ) (s : ℕ → ℝ) : Prop :=
  IsSortedIn (I.R : ℝ) m s ∧ IsPNE I.μ I.Pc (profileOf m s)

/-- `min({y ∈ 2^{−i} ℤ | y > s})`. -/
def nextBit (i : ℕ) (s : ℝ) : ℝ := ((⌊s * 2 ^ i⌋ + 1 : ℤ) : ℝ) / 2 ^ i

/-- Algorithm 1 line 3: the least `j ∈ [m]` with `s_j ∉ bit(i)` (`none` = `Null`). -/
def firstOutside (R : ℕ) (i m : ℕ) (s : ℕ → ℝ) : Option ℕ :=
  (List.range' 1 m).find? (fun j => decide (s j ∉ bit R i))

/-- The state of Algorithm 2: the profile, the index `j`, the current `x`, and whether the loop
has broken out (line 9). -/
structure A2State where
  s : ℕ → ℝ
  j : ℕ
  x : ℝ
  done : Bool

/-- `B₂(s_t, Pv)` for an index `t` (empty when `t > m`). -/
def b2Idx (Pv : Finset ℕ) (m : ℕ) (s : ℕ → ℝ) (t : ℕ) : Finset ℝ :=
  if 1 ≤ t ∧ t ≤ m then refl2Finset Pv (s t) else ∅

/-- Algorithm 2 line 3: `z = max {y ∈ B₂(s_{j+1}) ∪ B₂(s_{j+2}) | x − ϵ ≤ y ≤ s_j}` (`⊥` = `Null`). -/
def a2Z (Pv : Finset ℕ) (m : ℕ) (ε : ℝ) (st : A2State) : WithBot ℝ :=
  ((b2Idx Pv m st.s (st.j + 1) ∪ b2Idx Pv m st.s (st.j + 2)).filter
    (fun y => st.x - ε ≤ y ∧ y ≤ st.s st.j)).max

/-- One while-iteration of Algorithm 2 (lines 3-15), called at iteration `i` of Algorithm 1 with
`ϵ = 2^{−i}`. -/
def a2Step (Pv : Finset ℕ) (m i : ℕ) (ε : ℝ) (st : A2State) : A2State :=
  if st.done then st else
  botElim (a2Z Pv m ε st)
    (if 2 ≤ st.j ∧ st.x - ε ≤ st.s (st.j - 1) then
        { st with s := Function.update st.s (st.j - 1) (st.x - ε), done := true }
      else { st with s := Function.update st.s st.j (st.x - ε), done := true })
    (fun z =>
      if z ∈ b2Idx Pv m st.s (st.j + 1) then
        { st with x := nextBit (i - 1) (st.s (st.j + 1)), j := st.j + 1 }
      else { st with x := nextBit (i - 1) (st.s (st.j + 2)), j := st.j + 2 })

/-- The state of Algorithm 2 at the start of its `n`-th while-iteration (`n = 0`: the call). -/
def a2Trace (Pv : Finset ℕ) (m i : ℕ) (ε : ℝ) (st0 : A2State) : ℕ → A2State
  | 0 => st0
  | n + 1 => a2Step Pv m i ε (a2Trace Pv m i ε st0 n)

/-- The call `Shift-Left(k, x, ϵ, i, m, S, Pv)`: the initial state. -/
def a2Init (s : ℕ → ℝ) (k : ℕ) (x : ℝ) : A2State := ⟨s, k, x, false⟩

/-- `ϵ = 2^{−i}`. -/
def epsOf (i : ℕ) : ℝ := 1 / 2 ^ i

/-- One pass of the while loop of Algorithm 1 with counter `i` on profile `s`: `none` if line 5
returns (`k = Null`), otherwise the profile after lines 6-12. -/
def a1Pass (Pv : Finset ℕ) (R m : ℕ) (i : ℕ) (s : ℕ → ℝ) : Option (ℕ → ℝ) :=
  match firstOutside R (i - 1) m s with
  | none => none
  | some k =>
    let x := nextBit (i - 1) (s k)
    let ε := epsOf i
    if k + 1 ≤ m ∧ s (k + 1) ≤ x - ε then
      some (Function.update (Function.update s (k + 1) (x - ε / 2)) k (x - ε))
    else if s k ≤ x - ε then
      some (Function.update s k (x - ε))
    else
      some (a2Trace Pv m i ε (a2Init s k x) (m + 1)).s

/-- The state of Algorithm 1: the profile and whether it has returned at line 5. -/
structure A1State where
  s : ℕ → ℝ
  halted : Bool

/-- The state of Algorithm 1 `Shift-Right(m, S, Pv)` after `t` passes of the while loop
(`S_t` of Appendix B.5); a returned run keeps its profile. -/
def a1After (Pv : Finset ℕ) (R m : ℕ) (s0 : ℕ → ℝ) : ℕ → A1State
  | 0 => ⟨s0, false⟩
  | t + 1 =>
    let st := a1After Pv R m s0 t
    if st.halted ∨ m < t + 1 then st else
    match a1Pass Pv R m (t + 1) st.s with
    | none => ⟨st.s, true⟩
    | some s' => ⟨s', false⟩

/-- Whether pass `i` of Algorithm 1 on profile `s` calls Shift-Left (line 12). -/
def a1CallsShiftLeft (R m : ℕ) (i : ℕ) (s : ℕ → ℝ) : Prop :=
  ∃ k, firstOutside R (i - 1) m s = some k ∧ ¬ (k + 1 ≤ m ∧ s (k + 1) ≤ nextBit (i - 1) (s k) - epsOf i) ∧
    nextBit (i - 1) (s k) - epsOf i < s k

/-- One step of Algorithm 3 (χ-shifting, PDF p. 13) at index `i`: if `s_i ∉ χᵢ`, with `x` the least
integer `> s_i`: if `s_{i+1} ∈ (s_i, x − 2i/2^m]` then `s_{i+1} := x − (2i − 1)/2^m`; then
`s_i := x − 2i/2^m`. -/
def a3Step (R m : ℕ) (i : ℕ) (s : ℕ → ℝ) : ℕ → ℝ :=
  if s i ∈ chiSet R m i then s else
  let x : ℝ := (⌊s i⌋ : ℝ) + 1
  let s1 := if i + 1 ≤ m ∧ s i < s (i + 1) ∧ s (i + 1) ≤ x - 2 * (i : ℝ) / 2 ^ m then
      Function.update s (i + 1) (x - (2 * (i : ℝ) - 1) / 2 ^ m) else s
  Function.update s1 i (x - 2 * (i : ℝ) / 2 ^ m)

/-- Algorithm 3 χ-shifting`(m, S, Pv)`: steps `i = 1, …, m` in order. -/
def a3Run (R m : ℕ) (s : ℕ → ℝ) : ℕ → ℝ :=
  (List.range' 1 m).foldl (fun s i => a3Step R m i s) s

end HotellingEq


