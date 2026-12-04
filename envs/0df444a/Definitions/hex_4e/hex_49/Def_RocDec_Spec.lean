-- Prove2me | Definitions.hex_4e.hex_49.Def_RocDec_Spec
-- name    : RocDec_Spec
-- status  : Definition
-- author  : @xuanji
-- created : 2026-12-04T12:52:17.536893+00:00
-- url     : https://prove2.me/theorems/4e497e62-04b6-5962-b337-92380a871743
-- title:
--   Roc Dec model: mathematical specification helpers
-- statement:
--   Mathematical notions used to state correctness theorems for the Lean model of Roc's `Dec`. Nothing here refers to Roc code.
--
--   1. `truncQ x` is the truncation of a rational $x$ toward $0$: $\lfloor x\rfloor$ if $x \ge 0$, $\lceil x \rceil$ otherwise.
--   2. `nearestMultiple x step ties` is the integer $k$ such that $k\cdot\mathrm{step}$ is the multiple of $\mathrm{step} > 0$ nearest to $x$; when $x$ is exactly halfway between two multiples, `AwayFromZero` takes the one farther from $0$ and `ToEven` the one with even $k$.
--   3. `intResult k` is `Ok k` if the integer $k$ lies in the range of the target fixed-width type and `Err(OutOfRange)` otherwise.
--   4. For integers $l, u, s$ and an upper-bound kind, `progLen l u s ub` is the number of $k \ge 0$ such that $l + ks$ satisfies the bound ($< u$ or $\le u$) when $s > 0$, and $0$ when $s \le 0$:
--   $$\mathrm{progLen} = \begin{cases} \lfloor (u-l-1)/s \rfloor + 1 & \text{Exclusive},\ l < u,\\ \lfloor (u-l)/s\rfloor + 1 & \text{Inclusive},\ l \le u,\\ 0 & \text{otherwise,}\end{cases}$$
--   and `progMembers l u s ub` is the list $[l, l+s, \dots, l + (\mathrm{progLen}-1)s]$.
--   5. `base256Value`, `NumeralLiteral.value` and `NumeralLiteral.WellFormed` give the rational value $\pm(\mathrm{before} + \mathrm{after}/10^{\mathrm{count}})$ of a Roc numeral literal, whose digits before and after the point are stored in base 256, and require the fractional digits to fit in `count` decimal places.
--   6. `parseDecimal` is a reference parser for strings of the form `-?[0-9]+(.[0-9]+)?` returning their exact rational value.
-- source:
--   roc-lang/roc @ 21861f7, src/build/roc/Builtin.roc — https://github.com/roc-lang/roc/blob/21861f7/src/build/roc/Builtin.roc#L7183-L7202

import Definitions.hex_e7.hex_60.Def_RocDec_Range

/-!
# Roc `Dec`: specification helpers

Mathematical notions used to state the correctness theorems for the Roc model
of `Dec`. Nothing here refers to the Roc code.
-/

set_option linter.dupNamespace false

namespace RocDec

/-- Truncation of a rational toward zero. -/
def truncQ (x : ℚ) : ℤ := if 0 ≤ x then ⌊x⌋ else ⌈x⌉

/-- The multiplier `k` of the multiple `k·step` of `step > 0` nearest to `x`.
When `x` lies exactly halfway between two multiples, `AwayFromZero` picks the
one farther from `0` and `ToEven` picks the one with an even multiplier. -/
def nearestMultiple (x step : ℚ) (ties : Ties) : ℤ :=
  let q := x / step
  let f := ⌊q⌋
  if q - f < 1 / 2 then f
  else if q - f > 1 / 2 then f + 1
  else
    match ties with
    | .AwayFromZero => if q < 0 then f else f + 1
    | .ToEven => if Even f then f else f + 1

/-- The result of converting the integer `k` to a fixed-width integer type:
`Ok k` when `k` is in range, `Err(OutOfRange)` otherwise. -/
def intResult {lo hi : ℤ} (k : ℤ) : Try (Bnd lo hi) OutOfRange :=
  match Bnd.ofInt? k with
  | some r => .ok r
  | none => .err .OutOfRange

/-- `x` satisfies the upper bound `upper` (`x < upper` or `x ≤ upper`). -/
def UpperBound.Within : UpperBound → ℤ → ℤ → Prop
  | .Exclusive, x, upper => x < upper
  | .Inclusive, x, upper => x ≤ upper

instance (ub : UpperBound) (x u : ℤ) : Decidable (ub.Within x u) := by
  cases ub <;> unfold UpperBound.Within <;> infer_instance

/-- The number of `k ≥ 0` with `l + k·s` within the bound `u` (for `s > 0`;
`0` when `s ≤ 0`). Here `/` is floor division since `s > 0`. -/
def progLen (l u s : ℤ) (ub : UpperBound) : ℕ :=
  if s ≤ 0 then 0
  else
    match ub with
    | .Exclusive => if l < u then ((u - l - 1) / s).toNat + 1 else 0
    | .Inclusive => if l ≤ u then ((u - l) / s).toNat + 1 else 0

/-- The members `l, l + s, l + 2s, …` of the progression within the bound, in
increasing order. -/
def progMembers (l u s : ℤ) (ub : UpperBound) : List ℤ :=
  (List.range (progLen l u s ub)).map fun k => l + k * s

/-- The value of a list of base-256 digits, most significant first. -/
def base256Value (ds : List U8) : ℕ := ds.foldl (fun acc d => acc * 256 + d.val.toNat) 0

/-- A numeral literal is well formed when its fractional digits fit in
`digits_after_pt_count` decimal places. -/
def NumeralLiteral.WellFormed (n : NumeralLiteral) : Prop :=
  base256Value n.digits_after_pt < 10 ^ n.digits_after_pt_count.val.toNat

/-- The rational value of a numeral literal:
`± (before + after / 10^count)`. -/
def NumeralLiteral.value (n : NumeralLiteral) : ℚ :=
  (if n.is_negative then -1 else 1) *
    ((base256Value n.digits_before_pt : ℚ) +
      (base256Value n.digits_after_pt : ℚ) / 10 ^ n.digits_after_pt_count.val.toNat)

/-- The value of a nonempty string of decimal digits (`none` if a character is
not a digit). -/
def digitsValue (cs : List Char) : Option ℕ :=
  cs.foldlM (fun acc c => if c.isDigit then some (acc * 10 + (c.toNat - '0'.toNat)) else none) 0

/-- Reference parser for decimal strings `-?[0-9]+(\.[0-9]+)?`, returning
their exact rational value. -/
def parseDecimal (s : String) : Option ℚ := do
  let (neg, body) := match s.toList with
    | '-' :: rest => (true, rest)
    | cs => (false, cs)
  let (ip, rest) := body.span (· ≠ '.')
  guard (ip ≠ [])
  let i ← digitsValue ip
  let q : ℚ ← match rest with
    | [] => pure (i : ℚ)
    | _ :: fp => do
      guard (fp ≠ [])
      let f ← digitsValue fp
      pure ((i : ℚ) + (f : ℚ) / 10 ^ fp.length)
  pure (if neg then -q else q)

end RocDec


