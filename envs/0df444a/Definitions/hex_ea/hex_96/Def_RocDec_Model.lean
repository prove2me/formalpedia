-- Prove2me | Definitions.hex_ea.hex_96.Def_RocDec_Model
-- name    : RocDec_Model
-- status  : Definition
-- author  : @xuanji
-- created : 2026-12-04T12:23:39.04504+00:00
-- url     : https://prove2.me/theorems/ea96f96a-d426-56ee-81e0-3d715948a51e
-- title:
--   Roc Dec model: line-by-line translation of the Roc code of Dec
-- statement:
--   Hand translation into Lean of every Roc-implemented public function of `Dec` in the Roc standard library (`roc-lang/roc` @ `21861f7`, `src/build/roc/Builtin.roc`, the `Dec` block at lines 16252–17502 and its helpers at lines 24590–24980), except `div_floor_by` (known to be buggy and used nowhere else) and `to_str`.
--
--   One Lean definition per Roc definition, with the same name, in namespace `RocDec.Dec` (methods) or `RocDec` (helpers such as `dec_round_to_multiple_try`, `numeral_to_str`). Each docstring quotes the Roc source and its line numbers. Conventions:
--
--   1. checked integer operators (`+`, `-`, `*` on `I128`) crash on overflow; `crash "…"` is `throw "…"`;
--   2. `?` and early returns become `do` notation over `RocM` and `Try`;
--   3. `while` loops become structural recursion (`foldl`/`foldr`) or well-founded recursion;
--   4. Roc records become structures (`RoundToOptions`, `ApproxTolerance`, `XY`, `ValueRest`);
--   5. functions that only forward to an out-of-scope builtin take `P : Prims`.
--
--   The covered functions include the constants `highest`, `lowest`, `e`, `pi`, `tau`; the predicates and orderings; `plus_try`, `minus_try` and the saturating variants; `is_approx_eq`; `sqrt`/`sqrt_try`; `floor`, `ceiling`, `trunc`, `round`, `round_to` and their `_try` forms; the thirty `round_to_*`, `floor_to_*`, `ceiling_to_*` integer conversions; `to_*_try`; `from_numeral`, `from_str`, the prefix parsers; and `to_hash`, `encode`, `decode`.
--
--   **Trust assumption.** This translation matches the Roc source.
-- source:
--   roc-lang/roc @ 21861f7, src/build/roc/Builtin.roc — https://github.com/roc-lang/roc/blob/21861f7/src/build/roc/Builtin.roc#L16252-L17502

import Definitions.hex_c1.hex_e1.Def_RocDec_Primitives

/-!
# Roc `Dec`: translation of the Roc code

Hand translation, one Lean `def` per Roc `def`, of the Roc-implemented public
functions of `Dec` in `roc-lang/roc` @ `21861f7`, `src/build/roc/Builtin.roc`
(the `Dec` block, lines 16252–17502, and its helpers, lines 24590–24980).
Each definition quotes its Roc source and line number.

Conventions: checked integer operations (`+`, `-`, `*`) crash on overflow
(`RocM`); `crash "…"` is `throw "…"`; Roc's `?` and early returns are
`do`-notation; tag unions are Lean inductives; records are structures. The
out-of-scope builtins are the fields of `P : Prims`.

Out of scope: `div_floor_by` (known to be buggy and unused by the rest of
`Dec`) and `to_str`.

**Trust assumption.** This translation matches the Roc source.
-/

set_option linter.dupNamespace false

namespace RocDec

/-- The `Dec` literal `0.0`. -/
def Dec.zero : Dec := Dec.lit 0
/-- The `Dec` literal `1.0`. -/
def Dec.one : Dec := Dec.lit 1000000000000000000

/-- `dec_attos_per_whole = 1000000000000000000` (Builtin.roc 24910–24911). -/
def dec_attos_per_whole : I128 := Bnd.lit 1000000000000000000

/-- The `I128` literal `1`. -/
def I128.one : I128 := Bnd.lit 1

/-- `order_from_raw` (Builtin.roc 28611–28616). -/
def order_from_raw : RawOrder → Order
  | .After => .After
  | .Before => .Before
  | .Same => .Same

/-- `out_of_range_try` (Builtin.roc 24902–24908):
```roc
out_of_range_try = |answer|
  if answer.success != 0 {
    Ok(answer.val_or_memory_garbage)
  } else {
    Err(OutOfRange)
  }
``` -/
def out_of_range_try {α : Type} (answer : TryUnsafe α) : Try α OutOfRange :=
  if answer.success.val ≠ 0 then .ok answer.val_or_memory_garbage else .err .OutOfRange

/-- `dec_to_*_try_unsafe` with the unconstrained garbage value fixed to `0`. -/
def dec_to_int_try_unsafe0 {lo hi : ℤ} (h : lo ≤ 0 ∧ 0 < hi) (d : Dec) : TryUnsafe (Bnd lo hi) :=
  dec_to_int_try_unsafe ⟨0, h.1, h.2⟩ d

/-- `dec_round_to_i128` (Builtin.roc 24913–24925):
```roc
dec_round_to_i128 = |self| {
  attos = Dec.to_attos(self)
  truncated = I128.div_trunc_by(attos, dec_attos_per_whole)
  remainder = I128.rem_by(attos, dec_attos_per_whole)
  if remainder >= 500000000000000000 {
    truncated + 1
  } else if remainder <= -500000000000000000 {
    truncated - 1
  } else {
    truncated
  }
}
``` -/
def dec_round_to_i128 (self : Dec) : RocM I128 := do
  let attos := Dec.to_attos self
  let truncated ← I128.div_trunc_by attos dec_attos_per_whole
  let remainder ← I128.rem_by attos dec_attos_per_whole
  if remainder.val ≥ 500000000000000000 then
    I128.plus truncated I128.one
  else if remainder.val ≤ -500000000000000000 then
    I128.minus truncated I128.one
  else
    pure truncated

/-- `dec_floor_to_i128 = |self| I128.div_floor_by(Dec.to_attos(self), dec_attos_per_whole)`
(Builtin.roc 24927–24928). -/
def dec_floor_to_i128 (self : Dec) : RocM I128 :=
  I128.div_floor_by (Dec.to_attos self) dec_attos_per_whole

/-- `dec_ceiling_to_i128 = |self| I128.div_ceil_by(Dec.to_attos(self), dec_attos_per_whole)`
(Builtin.roc 24930–24931). -/
def dec_ceiling_to_i128 (self : Dec) : RocM I128 :=
  I128.div_ceil_by (Dec.to_attos self) dec_attos_per_whole

/-- `dec_attos_multiple_try` (Builtin.roc 24934–24939):
```roc
dec_attos_multiple_try = |quotient, step_attos|
  match I128.times_try(quotient, step_attos) {
    Ok(attos) => Ok(Dec.from_attos(attos))
    Err(Overflow) => Err(Overflow)
  }
``` -/
def dec_attos_multiple_try (quotient step_attos : I128) : Try Dec Overflow :=
  match I128.times_try quotient step_attos with
  | .ok attos => .ok (Dec.from_attos attos)
  | .err .Overflow => .err .Overflow

/-- `dec_round_to_multiple_try` (Builtin.roc 24944–24968):
```roc
dec_round_to_multiple_try = |self, step_attos, ties| {
  attos = Dec.to_attos(self)
  truncated = I128.div_trunc_by(attos, step_attos)
  remainder_magnitude = I128.abs(I128.rem_by(attos, step_attos))
  distance_to_next = step_attos - remainder_magnitude
  away = if remainder_magnitude > distance_to_next {
    True
  } else if remainder_magnitude < distance_to_next {
    False
  } else {
    match ties {
      AwayFromZero => True
      ToEven => I128.is_odd(truncated)
    }
  }
  quotient = if !away {
    truncated
  } else if attos < 0 {
    truncated - 1
  } else {
    truncated + 1
  }
  dec_attos_multiple_try(quotient, step_attos)
}
``` -/
def dec_round_to_multiple_try (self : Dec) (step_attos : I128) (ties : Ties) :
    RocM (Try Dec Overflow) := do
  let attos := Dec.to_attos self
  let truncated ← I128.div_trunc_by attos step_attos
  let remainder_magnitude ← I128.abs (← I128.rem_by attos step_attos)
  let distance_to_next ← I128.minus step_attos remainder_magnitude
  let away : Bool :=
    if remainder_magnitude.val > distance_to_next.val then true
    else if remainder_magnitude.val < distance_to_next.val then false
    else
      match ties with
      | .AwayFromZero => true
      | .ToEven => I128.is_odd truncated
  let quotient ←
    if !away then pure truncated
    else if attos.val < 0 then I128.minus truncated I128.one
    else I128.plus truncated I128.one
  pure (dec_attos_multiple_try quotient step_attos)

/-- `base256_to_decimal_digits`'s inner helper `decimal_append_carry_reversed`
(Builtin.roc 24666–24677): append the decimal digits of `carry`, least
significant first. (`U8`/`U16` arithmetic in the numeral helpers is modelled with
natural numbers; all values stay far below `2¹⁶`.) -/
def decimal_append_carry_reversed (reversed : List ℕ) (carry : ℕ) : List ℕ :=
  if h : carry > 0 then
    decimal_append_carry_reversed (reversed ++ [carry % 10]) (carry / 10)
  else reversed
termination_by carry
decreasing_by omega

/-- `decimal_digits_mul_add` (Builtin.roc 24650–24664):
```roc
decimal_digits_mul_add = |digits, multiplier, addend| {
  var $carry = addend
  var $reversed = u8_list_with_capacity(u8_list_len(digits) + 4)
  var $index = u8_list_len(digits)
  while $index > 0 {
    $index = $index - 1
    digit = u8_list_get_unsafe(digits, $index)
    total = U8.to_u16(digit) * multiplier + $carry
    $carry = total / 10
    $reversed = u8_append($reversed, U16.to_u8_wrap(total % 10))
  }
  u8_rev(decimal_append_carry_reversed($reversed, $carry))
}
```
The loop runs over `digits` from the last element to the first (`foldr`). -/
def decimal_digits_mul_add (digits : List ℕ) (multiplier addend : ℕ) : List ℕ :=
  let r := digits.foldr
    (fun digit (acc : List ℕ × ℕ) =>
      let total := digit * multiplier + acc.2
      (acc.1 ++ [total % 10], total / 10))
    ([], addend)
  (decimal_append_carry_reversed r.1 r.2).reverse

/-- `trim_leading_zero_digits` (Builtin.roc 24679–24689): drop leading zeros,
keeping at least one digit. -/
def trim_leading_zero_digits : List ℕ → List ℕ
  | 0 :: d :: ds => trim_leading_zero_digits (d :: ds)
  | ds => ds

/-- `base256_to_decimal_digits` (Builtin.roc 24636–24648):
```roc
base256_to_decimal_digits = |base256_digits| {
  var $decimal_digits = u8_single(0)
  var $index = 0
  len = u8_list_len(base256_digits)
  while $index < len {
    $decimal_digits = decimal_digits_mul_add($decimal_digits, 256, U8.to_u16(u8_list_get_unsafe(base256_digits, $index)))
    $index = $index + 1
  }
  trim_leading_zero_digits($decimal_digits)
}
``` -/
def base256_to_decimal_digits (base256_digits : List U8) : List ℕ :=
  trim_leading_zero_digits
    (base256_digits.foldl (fun acc d => decimal_digits_mul_add acc 256 d.val.toNat) [0])

/-- `decimal_digits_to_bytes` (Builtin.roc 24691–24702): add `48` (`'0'`) to each digit. -/
def decimal_digits_to_bytes (digits : List ℕ) : List ℕ := digits.map (· + 48)

/-- `bytes_to_str` (Builtin.roc 25056–25061): UTF-8 decoding. -/
def bytes_to_str (bytes : List ℕ) : Try String OutOfRange :=
  match String.fromUTF8? ⟨(bytes.map Nat.toUInt8).toArray⟩ with
  | some s => .ok s
  | none => .err .OutOfRange

/-- The payload of `Num.Numeral.Literal` (Builtin.roc 7183–7202): the sign and
the base-256 digits (most significant first) of the digits before and after the
decimal point, and the number of decimal digits after the point. -/
structure NumeralLiteral where
  is_negative : Bool
  digits_before_pt : List U8
  digits_after_pt : List U8
  digits_after_pt_count : U64

/-- `Num.Numeral` (Builtin.roc 7183). -/
inductive Numeral where
  | Literal (lit : NumeralLiteral)

/-- `numeral_to_str` (Builtin.roc 24601–24634):
```roc
numeral_to_str = |numeral|
  match numeral {
    Literal({ is_negative, digits_before_pt, digits_after_pt, digits_after_pt_count }) => {
      int_digits = base256_to_decimal_digits(digits_before_pt)
      int_bytes = decimal_digits_to_bytes(int_digits)
      frac_bytes = if digits_after_pt_count == 0 {
        u8_list_with_capacity(0)
      } else {
        frac_digits = base256_to_decimal_digits(digits_after_pt)
        frac_len = u8_list_len(frac_digits)
        padded_frac_digits = if frac_len < digits_after_pt_count {
          u8_concat(u8_repeat(0, digits_after_pt_count - frac_len), frac_digits)
        } else {
          frac_digits
        }
        u8_concat(u8_single(46), decimal_digits_to_bytes(padded_frac_digits))
      }
      sign_bytes = if is_negative { u8_single(45) } else { u8_list_with_capacity(0) }
      bytes = u8_concat(sign_bytes, u8_concat(int_bytes, frac_bytes))
      match bytes_to_str(bytes) {
        Ok(str) => Ok(str)
        Err(_) => Err(InvalidNumeral("invalid numeric literal"))
      }
    }
  }
``` -/
def numeral_to_str : Numeral → Try String InvalidNumeral
  | .Literal ⟨is_negative, digits_before_pt, digits_after_pt, digits_after_pt_count⟩ =>
    let int_digits := base256_to_decimal_digits digits_before_pt
    let int_bytes := decimal_digits_to_bytes int_digits
    let frac_bytes : List ℕ :=
      if digits_after_pt_count.val = 0 then []
      else
        let frac_digits := base256_to_decimal_digits digits_after_pt
        let frac_len := frac_digits.length
        let padded_frac_digits :=
          if (frac_len : ℤ) < digits_after_pt_count.val then
            List.replicate (digits_after_pt_count.val.toNat - frac_len) 0 ++ frac_digits
          else frac_digits
        [46] ++ decimal_digits_to_bytes padded_frac_digits
    let sign_bytes : List ℕ := if is_negative then [45] else []
    let bytes := sign_bytes ++ (int_bytes ++ frac_bytes)
    match bytes_to_str bytes with
    | .ok str => .ok str
    | .err _ => .err (.InvalidNumeral "invalid numeric literal")

/-- `from_numeral_with` (Builtin.roc 24590–24599):
```roc
from_numeral_with = |numeral, parse|
  match numeral_to_str(numeral) {
    Err(err) => Err(err)
    Ok(str) =>
      match parse(str) {
        Ok(num) => Ok(num)
        Err(_) => Err(InvalidNumeral("invalid numeric literal"))
      }
  }
``` -/
def from_numeral_with {α ε : Type} (numeral : Numeral) (parse : String → Try α ε) :
    Try α InvalidNumeral :=
  match numeral_to_str numeral with
  | .err err => .err err
  | .ok str =>
    match parse str with
    | .ok num => .ok num
    | .err _ => .err (.InvalidNumeral "invalid numeric literal")

/-- `bad_num_str` (Builtin.roc 28618–28622). -/
def bad_num_str {α : Type} : Try α Unit → Try α BadNumStr
  | .ok value => .ok value
  | .err _ => .err .BadNumStr

/-- `dec_from_str = |str| bad_num_str(dec_from_str_raw(str))` (Builtin.roc 24418–24419). -/
def dec_from_str (P : Prims) (str : String) : Try Dec BadNumStr :=
  bad_num_str (P.dec_from_str_raw str)

/-- The record `{ value : Dec, rest : β }`. -/
structure ValueRest (β : Type) where
  value : Dec
  rest : β

/-- The record `{ step : Dec, ties : [AwayFromZero, ToEven] }`. -/
structure RoundToOptions where
  step : Dec
  ties : Ties

/-- The record `{ rel : Dec, abs : Dec }`. -/
structure ApproxTolerance where
  rel : Dec
  abs : Dec

/-- The record `{ x : Dec, y : Dec }`. -/
structure XY where
  x : Dec
  y : Dec

namespace Dec

/-- `default = || 0.0` (Builtin.roc 16262–16263). -/
def default (_ : Unit) : Dec := Dec.lit 0

/-- `highest = 170141183460469231731.687303715884105727` (Builtin.roc 16271–16272). -/
def highest : Dec := Dec.lit 170141183460469231731687303715884105727

/-- `lowest = -170141183460469231731.687303715884105728` (Builtin.roc 16280–16281). -/
def lowest : Dec := Dec.lit (-170141183460469231731687303715884105728)

/-- `e = 2.718281828459045235` (Builtin.roc 16285–16286). -/
def e : Dec := Dec.lit 2718281828459045235

/-- `pi = 3.141592653589793238` (Builtin.roc 16290–16291). -/
def pi : Dec := Dec.lit 3141592653589793238

/-- `tau = 6.283185307179586476` (Builtin.roc 16295–16296). -/
def tau : Dec := Dec.lit 6283185307179586476

/-- `is_zero = |self| self == 0` (Builtin.roc 16332–16333). -/
def is_zero (self : Dec) : Bool := is_eq self Dec.zero

/-- `is_negative = |self| self < 0` (Builtin.roc 16341–16342). -/
def is_negative (self : Dec) : Bool := is_lt self Dec.zero

/-- `is_positive = |self| self > 0` (Builtin.roc 16350–16351). -/
def is_positive (self : Dec) : Bool := is_gt self Dec.zero

/-- `to_hash = |num, hasher| Hasher.write_dec(hasher, num)` (Builtin.roc 16362–16363);
`write_dec` is the hasher's method. -/
def to_hash {H : Type} (write_dec : H → Dec → H) (num : Dec) (hasher : H) : H :=
  write_dec hasher num

/-- `order_relative_to = |a, b| order_from_raw(dec_order_raw(a, b))` (Builtin.roc 16405–16406). -/
def order_relative_to (a b : Dec) : Order := order_from_raw (dec_order_raw a b)

/-- `max = |a, b| if (a > b) a else b` (Builtin.roc 16414–16419). -/
def max (a b : Dec) : Dec := if is_gt a b then a else b

/-- `min = |a, b| if (a < b) a else b` (Builtin.roc 16427–16432). -/
def min (a b : Dec) : Dec := if is_lt a b then a else b

/-- `minus_try` (Builtin.roc 16567–16577):
```roc
minus_try = |a, b| {
  a_attos = Dec.to_attos(a)
  b_attos = Dec.to_attos(b)
  if a_attos.minus_overflows(b_attos) {
    Err(Overflow)
  } else {
    Ok(Dec.from_attos(a_attos.minus_wrap(b_attos)))
  }
}
``` -/
def minus_try (a b : Dec) : Try Dec Overflow :=
  let a_attos := to_attos a
  let b_attos := to_attos b
  if I128.minus_overflows a_attos b_attos then .err .Overflow
  else .ok (from_attos (I128.minus_wrap a_attos b_attos))

/-- `is_approx_eq` (Builtin.roc 16455–16477):
```roc
is_approx_eq = |a, b, { rel, abs: abs_tolerance }| {
  if !(rel >= 0.0 and rel <= 1.0 and abs_tolerance >= 0.0) {
    crash "Dec.is_approx_eq: rel must be in [0, 1] and abs non-negative"
  }
  if a == b {
    True
  } else {
    diff_result = if (a > b) Dec.minus_try(a, b) else Dec.minus_try(b, a)
    match diff_result {
      Ok(diff) => {
        magnitude = if a == Dec.lowest or b == Dec.lowest {
          Dec.highest
        } else {
          Dec.max(Dec.abs(a), Dec.abs(b))
        }
        diff <= Dec.max(abs_tolerance, rel * magnitude)
      }
      Err(Overflow) => False
    }
  }
}
``` -/
def is_approx_eq (a b : Dec) (tol : ApproxTolerance) : RocM Bool := do
  let rel := tol.rel
  let abs_tolerance := tol.abs
  if !(is_gte rel Dec.zero && is_lte rel Dec.one && is_gte abs_tolerance Dec.zero) then
    throw "Dec.is_approx_eq: rel must be in [0, 1] and abs non-negative"
  if is_eq a b then
    pure true
  else
    let diff_result := if is_gt a b then minus_try a b else minus_try b a
    match diff_result with
    | .ok diff => do
      let magnitude ←
        if is_eq a lowest || is_eq b lowest then pure highest
        else do
          let abs_a ← Dec.abs a
          let abs_b ← Dec.abs b
          pure (Dec.max abs_a abs_b)
      let scaled ← times rel magnitude
      pure (is_lte diff (Dec.max abs_tolerance scaled))
    | .err .Overflow => pure false

/-- `plus_try` (Builtin.roc 16504–16514):
```roc
plus_try = |a, b| {
  a_attos = Dec.to_attos(a)
  b_attos = Dec.to_attos(b)
  if a_attos.plus_overflows(b_attos) {
    Err(Overflow)
  } else {
    Ok(Dec.from_attos(a_attos.plus_wrap(b_attos)))
  }
}
``` -/
def plus_try (a b : Dec) : Try Dec Overflow :=
  let a_attos := to_attos a
  let b_attos := to_attos b
  if I128.plus_overflows a_attos b_attos then .err .Overflow
  else .ok (from_attos (I128.plus_wrap a_attos b_attos))

/-- `plus_saturated` (Builtin.roc 16542–16556):
```roc
plus_saturated = |a, b| {
  a_attos = Dec.to_attos(a)
  b_attos = Dec.to_attos(b)
  if a_attos.plus_overflows(b_attos) {
    if b_attos > 0 { Dec.highest } else { Dec.lowest }
  } else {
    Dec.from_attos(a_attos.plus_wrap(b_attos))
  }
}
``` -/
def plus_saturated (a b : Dec) : Dec :=
  let a_attos := to_attos a
  let b_attos := to_attos b
  if I128.plus_overflows a_attos b_attos then
    if b_attos.val > 0 then highest else lowest
  else from_attos (I128.plus_wrap a_attos b_attos)

/-- `minus_saturated` (Builtin.roc 16587–16601):
```roc
minus_saturated = |a, b| {
  a_attos = Dec.to_attos(a)
  b_attos = Dec.to_attos(b)
  if a_attos.minus_overflows(b_attos) {
    if b_attos > 0 { Dec.lowest } else { Dec.highest }
  } else {
    Dec.from_attos(a_attos.minus_wrap(b_attos))
  }
}
``` -/
def minus_saturated (a b : Dec) : Dec :=
  let a_attos := to_attos a
  let b_attos := to_attos b
  if I128.minus_overflows a_attos b_attos then
    if b_attos.val > 0 then lowest else highest
  else from_attos (I128.minus_wrap a_attos b_attos)

/-- `pow = |base, exponent| dec_pow_unsafe(base, exponent)` (Builtin.roc 16627–16628). -/
def pow (P : Prims) (base exponent : Dec) : RocM Dec := P.dec_pow_unsafe base exponent

/-- `sqrt_try` (Builtin.roc 16645–16651):
```roc
sqrt_try = |self|
  if self < 0 {
    Err(SqrtOfNegative)
  } else {
    Ok(dec_sqrt_unsafe(self))
  }
``` -/
def sqrt_try (P : Prims) (self : Dec) : Try Dec SqrtOfNegative :=
  if is_lt self Dec.zero then .err .SqrtOfNegative else .ok (P.dec_sqrt_unsafe self)

/-- `sqrt` (Builtin.roc 16633–16640):
```roc
sqrt = |self|
  match Dec.sqrt_try(self) {
    Ok(value) => value
    Err(SqrtOfNegative) => { crash "Dec.sqrt of negative number" }
  }
``` -/
def sqrt (P : Prims) (self : Dec) : RocM Dec :=
  match sqrt_try P self with
  | .ok value => pure value
  | .err .SqrtOfNegative => throw "Dec.sqrt of negative number"

/-- `sin = |self| dec_sin_unsafe(self)` (Builtin.roc 16655–16656). -/
def sin (P : Prims) (self : Dec) : Dec := P.dec_sin_unsafe self
/-- `cos = |self| dec_cos_unsafe(self)` (Builtin.roc 16660–16661). -/
def cos (P : Prims) (self : Dec) : Dec := P.dec_cos_unsafe self
/-- `tan = |self| dec_tan_unsafe(self)` (Builtin.roc 16666–16667). -/
def tan (P : Prims) (self : Dec) : RocM Dec := P.dec_tan_unsafe self
/-- `asin = |self| dec_asin_unsafe(self)` (Builtin.roc 16671–16672). -/
def asin (P : Prims) (self : Dec) : RocM Dec := P.dec_asin_unsafe self
/-- `acos = |self| dec_acos_unsafe(self)` (Builtin.roc 16676–16677). -/
def acos (P : Prims) (self : Dec) : RocM Dec := P.dec_acos_unsafe self
/-- `atan = |self| dec_atan_unsafe(self)` (Builtin.roc 16681–16682). -/
def atan (P : Prims) (self : Dec) : RocM Dec := P.dec_atan_unsafe self
/-- `atan2 = |{ x, y }| dec_atan2_unsafe(y, x)` (Builtin.roc 16687–16688). -/
def atan2 (P : Prims) (xy : XY) : RocM Dec := P.dec_atan2_unsafe xy.y xy.x

/-- `round_try = |self| dec_round_to_multiple_try(self, dec_attos_per_whole, AwayFromZero)`
(Builtin.roc 16762–16763). -/
def round_try (self : Dec) : RocM (Try Dec Overflow) :=
  dec_round_to_multiple_try self dec_attos_per_whole .AwayFromZero

/-- `round` (Builtin.roc 16746–16753):
```roc
round = |self|
  match Dec.round_try(self) {
    Ok(rounded) => rounded
    Err(Overflow) => { crash "Dec.round overflowed" }
  }
``` -/
def round (self : Dec) : RocM Dec := do
  match ← round_try self with
  | .ok rounded => pure rounded
  | .err .Overflow => throw "Dec.round overflowed"

/-- `floor_try = |self| dec_attos_multiple_try(I128.div_floor_by(Dec.to_attos(self), dec_attos_per_whole), dec_attos_per_whole)`
(Builtin.roc 16790–16791). -/
def floor_try (self : Dec) : RocM (Try Dec Overflow) := do
  let q ← I128.div_floor_by (to_attos self) dec_attos_per_whole
  pure (dec_attos_multiple_try q dec_attos_per_whole)

/-- `floor` (Builtin.roc 16774–16781):
```roc
floor = |self|
  match Dec.floor_try(self) {
    Ok(floored) => floored
    Err(Overflow) => { crash "Dec.floor overflowed" }
  }
``` -/
def floor (self : Dec) : RocM Dec := do
  match ← floor_try self with
  | .ok floored => pure floored
  | .err .Overflow => throw "Dec.floor overflowed"

/-- `ceiling_try = |self| dec_attos_multiple_try(I128.div_ceil_by(Dec.to_attos(self), dec_attos_per_whole), dec_attos_per_whole)`
(Builtin.roc 16818–16819). -/
def ceiling_try (self : Dec) : RocM (Try Dec Overflow) := do
  let q ← I128.div_ceil_by (to_attos self) dec_attos_per_whole
  pure (dec_attos_multiple_try q dec_attos_per_whole)

/-- `ceiling` (Builtin.roc 16802–16809):
```roc
ceiling = |self|
  match Dec.ceiling_try(self) {
    Ok(ceiled) => ceiled
    Err(Overflow) => { crash "Dec.ceiling overflowed" }
  }
``` -/
def ceiling (self : Dec) : RocM Dec := do
  match ← ceiling_try self with
  | .ok ceiled => pure ceiled
  | .err .Overflow => throw "Dec.ceiling overflowed"

/-- `trunc = |self| Dec.from_attos(I128.div_trunc_by(Dec.to_attos(self), dec_attos_per_whole) * dec_attos_per_whole)`
(Builtin.roc 16828–16829). -/
def trunc (self : Dec) : RocM Dec := do
  let q ← I128.div_trunc_by (to_attos self) dec_attos_per_whole
  let m ← I128.times q dec_attos_per_whole
  pure (from_attos m)

/-- `round_to_try` (Builtin.roc 16867–16874):
```roc
round_to_try = |self, { step, ties }| {
  step_attos = Dec.to_attos(step)
  if step_attos <= 0 {
    crash "Dec.round_to: step must be positive"
  }
  dec_round_to_multiple_try(self, step_attos, ties)
}
``` -/
def round_to_try (self : Dec) (options : RoundToOptions) : RocM (Try Dec Overflow) := do
  let step_attos := to_attos options.step
  if step_attos.val ≤ 0 then
    throw "Dec.round_to: step must be positive"
  dec_round_to_multiple_try self step_attos options.ties

/-- `round_to` (Builtin.roc 16850–16857):
```roc
round_to = |self, options|
  match Dec.round_to_try(self, options) {
    Ok(rounded) => rounded
    Err(Overflow) => { crash "Dec.round_to overflowed" }
  }
``` -/
def round_to (self : Dec) (options : RoundToOptions) : RocM Dec := do
  match ← round_to_try self options with
  | .ok rounded => pure rounded
  | .err .Overflow => throw "Dec.round_to overflowed"

/-- `round_to_i8_try = |self| I128.to_i8_try(dec_round_to_i128(self))` (Builtin.roc 16881). -/
def round_to_i8_try (self : Dec) : RocM (Try I8 OutOfRange) := I128.to_i8_try <$> dec_round_to_i128 self

/-- `round_to_i16_try = |self| I128.to_i16_try(dec_round_to_i128(self))` (Builtin.roc 16888). -/
def round_to_i16_try (self : Dec) : RocM (Try I16 OutOfRange) := I128.to_i16_try <$> dec_round_to_i128 self

/-- `round_to_i32_try = |self| I128.to_i32_try(dec_round_to_i128(self))` (Builtin.roc 16895). -/
def round_to_i32_try (self : Dec) : RocM (Try I32 OutOfRange) := I128.to_i32_try <$> dec_round_to_i128 self

/-- `round_to_i64_try = |self| I128.to_i64_try(dec_round_to_i128(self))` (Builtin.roc 16902). -/
def round_to_i64_try (self : Dec) : RocM (Try I64 OutOfRange) := I128.to_i64_try <$> dec_round_to_i128 self

/-- `round_to_i128 = |self| dec_round_to_i128(self)` (Builtin.roc 16909). -/
def round_to_i128 (self : Dec) : RocM I128 := dec_round_to_i128 self

/-- `round_to_u8_try = |self| I128.to_u8_try(dec_round_to_i128(self))` (Builtin.roc 16916). -/
def round_to_u8_try (self : Dec) : RocM (Try U8 OutOfRange) := I128.to_u8_try <$> dec_round_to_i128 self

/-- `round_to_u16_try = |self| I128.to_u16_try(dec_round_to_i128(self))` (Builtin.roc 16923). -/
def round_to_u16_try (self : Dec) : RocM (Try U16 OutOfRange) := I128.to_u16_try <$> dec_round_to_i128 self

/-- `round_to_u32_try = |self| I128.to_u32_try(dec_round_to_i128(self))` (Builtin.roc 16930). -/
def round_to_u32_try (self : Dec) : RocM (Try U32 OutOfRange) := I128.to_u32_try <$> dec_round_to_i128 self

/-- `round_to_u64_try = |self| I128.to_u64_try(dec_round_to_i128(self))` (Builtin.roc 16937). -/
def round_to_u64_try (self : Dec) : RocM (Try U64 OutOfRange) := I128.to_u64_try <$> dec_round_to_i128 self

/-- `round_to_u128_try = |self| I128.to_u128_try(dec_round_to_i128(self))` (Builtin.roc 16944). -/
def round_to_u128_try (self : Dec) : RocM (Try U128 OutOfRange) := I128.to_u128_try <$> dec_round_to_i128 self

/-- `floor_to_i8_try = |self| I128.to_i8_try(dec_floor_to_i128(self))` (Builtin.roc 16951). -/
def floor_to_i8_try (self : Dec) : RocM (Try I8 OutOfRange) := I128.to_i8_try <$> dec_floor_to_i128 self

/-- `floor_to_i16_try = |self| I128.to_i16_try(dec_floor_to_i128(self))` (Builtin.roc 16958). -/
def floor_to_i16_try (self : Dec) : RocM (Try I16 OutOfRange) := I128.to_i16_try <$> dec_floor_to_i128 self

/-- `floor_to_i32_try = |self| I128.to_i32_try(dec_floor_to_i128(self))` (Builtin.roc 16965). -/
def floor_to_i32_try (self : Dec) : RocM (Try I32 OutOfRange) := I128.to_i32_try <$> dec_floor_to_i128 self

/-- `floor_to_i64_try = |self| I128.to_i64_try(dec_floor_to_i128(self))` (Builtin.roc 16972). -/
def floor_to_i64_try (self : Dec) : RocM (Try I64 OutOfRange) := I128.to_i64_try <$> dec_floor_to_i128 self

/-- `floor_to_i128 = |self| dec_floor_to_i128(self)` (Builtin.roc 16979). -/
def floor_to_i128 (self : Dec) : RocM I128 := dec_floor_to_i128 self

/-- `floor_to_u8_try = |self| I128.to_u8_try(dec_floor_to_i128(self))` (Builtin.roc 16986). -/
def floor_to_u8_try (self : Dec) : RocM (Try U8 OutOfRange) := I128.to_u8_try <$> dec_floor_to_i128 self

/-- `floor_to_u16_try = |self| I128.to_u16_try(dec_floor_to_i128(self))` (Builtin.roc 16993). -/
def floor_to_u16_try (self : Dec) : RocM (Try U16 OutOfRange) := I128.to_u16_try <$> dec_floor_to_i128 self

/-- `floor_to_u32_try = |self| I128.to_u32_try(dec_floor_to_i128(self))` (Builtin.roc 17000). -/
def floor_to_u32_try (self : Dec) : RocM (Try U32 OutOfRange) := I128.to_u32_try <$> dec_floor_to_i128 self

/-- `floor_to_u64_try = |self| I128.to_u64_try(dec_floor_to_i128(self))` (Builtin.roc 17007). -/
def floor_to_u64_try (self : Dec) : RocM (Try U64 OutOfRange) := I128.to_u64_try <$> dec_floor_to_i128 self

/-- `floor_to_u128_try = |self| I128.to_u128_try(dec_floor_to_i128(self))` (Builtin.roc 17014). -/
def floor_to_u128_try (self : Dec) : RocM (Try U128 OutOfRange) := I128.to_u128_try <$> dec_floor_to_i128 self

/-- `ceiling_to_i8_try = |self| I128.to_i8_try(dec_ceiling_to_i128(self))` (Builtin.roc 17021). -/
def ceiling_to_i8_try (self : Dec) : RocM (Try I8 OutOfRange) := I128.to_i8_try <$> dec_ceiling_to_i128 self

/-- `ceiling_to_i16_try = |self| I128.to_i16_try(dec_ceiling_to_i128(self))` (Builtin.roc 17028). -/
def ceiling_to_i16_try (self : Dec) : RocM (Try I16 OutOfRange) := I128.to_i16_try <$> dec_ceiling_to_i128 self

/-- `ceiling_to_i32_try = |self| I128.to_i32_try(dec_ceiling_to_i128(self))` (Builtin.roc 17035). -/
def ceiling_to_i32_try (self : Dec) : RocM (Try I32 OutOfRange) := I128.to_i32_try <$> dec_ceiling_to_i128 self

/-- `ceiling_to_i64_try = |self| I128.to_i64_try(dec_ceiling_to_i128(self))` (Builtin.roc 17042). -/
def ceiling_to_i64_try (self : Dec) : RocM (Try I64 OutOfRange) := I128.to_i64_try <$> dec_ceiling_to_i128 self

/-- `ceiling_to_i128 = |self| dec_ceiling_to_i128(self)` (Builtin.roc 17049). -/
def ceiling_to_i128 (self : Dec) : RocM I128 := dec_ceiling_to_i128 self

/-- `ceiling_to_u8_try = |self| I128.to_u8_try(dec_ceiling_to_i128(self))` (Builtin.roc 17056). -/
def ceiling_to_u8_try (self : Dec) : RocM (Try U8 OutOfRange) := I128.to_u8_try <$> dec_ceiling_to_i128 self

/-- `ceiling_to_u16_try = |self| I128.to_u16_try(dec_ceiling_to_i128(self))` (Builtin.roc 17063). -/
def ceiling_to_u16_try (self : Dec) : RocM (Try U16 OutOfRange) := I128.to_u16_try <$> dec_ceiling_to_i128 self

/-- `ceiling_to_u32_try = |self| I128.to_u32_try(dec_ceiling_to_i128(self))` (Builtin.roc 17070). -/
def ceiling_to_u32_try (self : Dec) : RocM (Try U32 OutOfRange) := I128.to_u32_try <$> dec_ceiling_to_i128 self

/-- `ceiling_to_u64_try = |self| I128.to_u64_try(dec_ceiling_to_i128(self))` (Builtin.roc 17077). -/
def ceiling_to_u64_try (self : Dec) : RocM (Try U64 OutOfRange) := I128.to_u64_try <$> dec_ceiling_to_i128 self

/-- `ceiling_to_u128_try = |self| I128.to_u128_try(dec_ceiling_to_i128(self))` (Builtin.roc 17084). -/
def ceiling_to_u128_try (self : Dec) : RocM (Try U128 OutOfRange) := I128.to_u128_try <$> dec_ceiling_to_i128 self

/-- `from_int_digits = |digits| dec_from_int_digits(digits)` (Builtin.roc 17094–17095). -/
def from_int_digits (P : Prims) (digits : List U8) : Try Dec OutOfRange :=
  P.dec_from_int_digits digits

/-- `from_dec_digits = |digits| dec_from_dec_digits(digits)` (Builtin.roc 17107–17108). -/
def from_dec_digits (P : Prims) (digits : List U8 × List U8) : Try Dec OutOfRange :=
  P.dec_from_dec_digits digits

/-- `from_numeral = |numeral| from_numeral_with(numeral, |str| dec_from_str(str))`
(Builtin.roc 17113–17114). -/
def from_numeral (P : Prims) (numeral : Numeral) : Try Dec InvalidNumeral :=
  from_numeral_with numeral (fun str => dec_from_str P str)

/-- `from_str = |str| dec_from_str(str)` (Builtin.roc 17126–17127). -/
def from_str (P : Prims) (str : String) : Try Dec BadNumStr := dec_from_str P str

/-- `from_str_prefix` (Builtin.roc 17147–17158):
```roc
from_str_prefix = |str| {
  parsed = dec_from_str_prefix_raw(str)
  if parsed.err == 0 {
    Ok({ value: parsed.value, rest: parsed.rest })
  } else if parsed.err == 1 {
    Err(NotANumber)
  } else {
    Err(OutOfRange)
  }
}
``` -/
def from_str_prefix (P : Prims) (str : String) : Try (ValueRest String) PrefixErr :=
  let parsed := P.dec_from_str_prefix_raw str
  if parsed.1.val = 0 then .ok ⟨parsed.2.2, parsed.2.1⟩
  else if parsed.1.val = 1 then .err .NotANumber
  else .err .OutOfRange

/-- `from_utf8_prefix` (Builtin.roc 17170–17181): as `from_str_prefix`, on bytes. -/
def from_utf8_prefix (P : Prims) (bytes : List U8) : Try (ValueRest (List U8)) PrefixErr :=
  let parsed := P.dec_from_utf8_prefix_raw bytes
  if parsed.1.val = 0 then .ok ⟨parsed.2.2, parsed.2.1⟩
  else if parsed.1.val = 1 then .err .NotANumber
  else .err .OutOfRange

/-- `to_i8_try = |num| out_of_range_try(dec_to_i8_try_unsafe(num))` (Builtin.roc 17206–17207). -/
def to_i8_try (num : Dec) : Try I8 OutOfRange :=
  out_of_range_try (dec_to_int_try_unsafe0 (by norm_num) num)
/-- `to_i16_try` (Builtin.roc 17230–17231). -/
def to_i16_try (num : Dec) : Try I16 OutOfRange :=
  out_of_range_try (dec_to_int_try_unsafe0 (by norm_num) num)
/-- `to_i32_try` (Builtin.roc 17254–17255). -/
def to_i32_try (num : Dec) : Try I32 OutOfRange :=
  out_of_range_try (dec_to_int_try_unsafe0 (by norm_num) num)
/-- `to_i64_try` (Builtin.roc 17273–17274). -/
def to_i64_try (num : Dec) : Try I64 OutOfRange :=
  out_of_range_try (dec_to_int_try_unsafe0 (by norm_num) num)
/-- `to_u8_try` (Builtin.roc 17308–17309). -/
def to_u8_try (num : Dec) : Try U8 OutOfRange :=
  out_of_range_try (dec_to_int_try_unsafe0 (by norm_num) num)
/-- `to_u16_try` (Builtin.roc 17332–17333). -/
def to_u16_try (num : Dec) : Try U16 OutOfRange :=
  out_of_range_try (dec_to_int_try_unsafe0 (by norm_num) num)
/-- `to_u32_try` (Builtin.roc 17356–17357). -/
def to_u32_try (num : Dec) : Try U32 OutOfRange :=
  out_of_range_try (dec_to_int_try_unsafe0 (by norm_num) num)
/-- `to_u64_try` (Builtin.roc 17379–17380). -/
def to_u64_try (num : Dec) : Try U64 OutOfRange :=
  out_of_range_try (dec_to_int_try_unsafe0 (by norm_num) num)
/-- `to_u128_try` (Builtin.roc 17398–17399). -/
def to_u128_try (num : Dec) : Try U128 OutOfRange :=
  out_of_range_try (dec_to_int_try_unsafe0 (by norm_num) num)
/-- `to_f32_try = |num| out_of_range_try(dec_to_f32_try_unsafe(num))` (Builtin.roc 17410–17411). -/
def to_f32_try (P : Prims) (num : Dec) : Try P.F32 OutOfRange :=
  out_of_range_try (P.dec_to_f32_try_unsafe num)

/-- `to_dec = |self| self` (Builtin.roc 17419–17420). -/
def to_dec (self : Dec) : Dec := self

/-- `to_dec_try = |self| Ok(self)` (Builtin.roc 17423–17424); the error type is empty. -/
def to_dec_try (self : Dec) : Try Dec Empty := .ok self

/-- `encode = |self, format| format.encode_dec(self)` (Builtin.roc 17488–17492);
`encode_dec` is the format's method. -/
def encode {F E Err : Type} (encode_dec : F → Dec → Try E Err) (self : Dec) (format : F) :
    Try E Err :=
  encode_dec format self

/-- `decode = |source, format| Fmt.decode_dec(format, source)` (Builtin.roc 17495–17500);
`decode_dec` is the format's method. -/
def decode {F S Err : Type} (decode_dec : F → S → Try Dec Err × S) (source : S) (format : F) :
    Try Dec Err × S :=
  decode_dec format source

end Dec

end RocDec


