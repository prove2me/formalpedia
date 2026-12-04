-- Prove2me | Definitions.hex_e7.hex_60.Def_RocDec_Range
-- name    : RocDec_Range
-- status  : Definition
-- author  : @xuanji
-- created : 2026-12-04T12:43:10.244725+00:00
-- url     : https://prove2.me/theorems/e760fa95-7d31-5baa-a572-d17f711b0712
-- title:
--   Roc Dec model: ranges, range lengths and iterators
-- statement:
--   Translation into Lean of the range code used by Roc's `Dec` (`roc-lang/roc` @ `21861f7`, `src/build/roc/Builtin.roc`): the `Num.Range` record with `step_by` and `iter` (lines 7100–7182), `range_with_step`, `range_len_dec`, `range_nonnegative_rem`, `range_standard_last`, `range_iter_standard` (lines 27343–27552), and `Dec.to`, `Dec.until` (lines 17437–17485), specialised to `Dec`.
--
--   A Roc range is described by a lower end $l$, an upper end $u$, a step $s$, an upper-bound kind (`Exclusive`: members are $< u$; `Inclusive`: members are $\le u$), a direction (`To`: increasing from $l$; `From`: decreasing to $l$), and a reported length `len_if_known` (`Ok(n)` or `Err(Unknown)`). The members are the terms $l + k s$, $k \ge 0$, of the progression anchored at $l$ that satisfy the upper bound. `range_len_dec` computes the reported length; Roc's `Iter.custom` crashes if a range yields more items than an `Ok` length it reported.
--
--   The file also contains `range_len_dec_fixed`, which is **not** Roc code: a proposed replacement for `range_len_dec` that computes the count exactly on attos with integer floor and ceiling division and returns `Err(Unknown)`, instead of crashing, when the count does not fit in a `U64`.
--
--   **Trust assumption.** This translation matches the Roc source.
-- source:
--   roc-lang/roc @ 21861f7, src/build/roc/Builtin.roc — https://github.com/roc-lang/roc/blob/21861f7/src/build/roc/Builtin.roc#L27343-L27613

import Definitions.hex_ea.hex_96.Def_RocDec_Model

/-!
# Roc `Dec`: ranges and iterators

Translation of the range code used by `Dec` (`roc-lang/roc` @ `21861f7`,
`src/build/roc/Builtin.roc`): `Num.Range` (7100–7182), `range_with_step`,
`range_len_dec`, `range_nonnegative_rem`, `range_standard_last`,
`range_iter_standard`, `iter_from_step`, `range_done` (27343–27613), and
`Dec.to`, `Dec.until` (17437–17485), all specialised to `num = Dec`.
Iterators are modelled by `RocDec.Iter` (state machines, see
`Definitions.Def_RocDec_Basic`).

`range_len_dec_fixed` is *not* Roc code: it is a proposed replacement for
`range_len_dec`, using integer ceiling division on attos.

**Trust assumption.** This translation matches the Roc source.
-/

set_option linter.dupNamespace false

namespace RocDec

/-- `Num.Range(Dec)` (Builtin.roc 7100–7107). -/
structure Range where
  lower : Dec
  upper : Dec
  step : Dec
  upper_bound : UpperBound
  direction : Direction
  len_if_known : Try U64 Unknown

/-- The `U64` literal `0`. -/
def U64.zero : U64 := Bnd.lit 0
/-- The `U64` literal `1`. -/
def U64.one : U64 := Bnd.lit 1

/-- Whether a progression from `lower` with step `step` has any member
satisfying the upper bound (the `has_members` test shared by `range_len_dec` and
`range_standard_last`):
```roc
has_members = step > 0 and match upper_bound {
  Exclusive => lower < upper
  Inclusive => lower <= upper
}
``` -/
def range_has_members (lower upper step : Dec) (upper_bound : UpperBound) : Bool :=
  Dec.is_gt step Dec.zero &&
    match upper_bound with
    | .Exclusive => Dec.is_lt lower upper
    | .Inclusive => Dec.is_lte lower upper

/-- `range_len_dec` (Builtin.roc 27387–27413):
```roc
range_len_dec = |lower, upper, step, upper_bound| {
  has_members = step > 0 and match upper_bound {
    Exclusive => lower < upper
    Inclusive => lower <= upper
  }
  if !has_members {
    Ok(0)
  } else {
    match upper.minus_try(lower) {
      Err(Overflow) => Err(Unknown)
      Ok(distance) => {
        count_try = match upper_bound {
          Exclusive => (distance / step).ceiling_to_u64_try()
          Inclusive => match (distance / step).floor_to_u64_try() {
            Err(OutOfRange) => Err(OutOfRange)
            Ok(base) => base.plus_try(1)
          }
        }
        match count_try {
          Ok(len) => Ok(len)
          Err(_) => Err(Unknown)
        }
      }
    }
  }
}
```
The error of `count_try` (a union of `OutOfRange` and `Overflow`) is only
matched with `Err(_)`, so it is erased to `Unit`. -/
def range_len_dec (lower upper step : Dec) (upper_bound : UpperBound) :
    RocM (Try U64 Unknown) := do
  if !range_has_members lower upper step upper_bound then
    pure (.ok U64.zero)
  else
    match Dec.minus_try upper lower with
    | .err .Overflow => pure (.err .Unknown)
    | .ok distance => do
      let count_try : Try U64 Unit ←
        match upper_bound with
        | .Exclusive => do
          let q ← Dec.div_by distance step
          let c ← Dec.ceiling_to_u64_try q
          pure (match c with
            | .ok n => .ok n
            | .err _ => .err ())
        | .Inclusive => do
          let q ← Dec.div_by distance step
          let f ← Dec.floor_to_u64_try q
          pure (match f with
            | .err .OutOfRange => .err ()
            | .ok base =>
              match U64.plus_try base U64.one with
              | .ok n => .ok n
              | .err _ => .err ())
      match count_try with
      | .ok len => pure (.ok len)
      | .err _ => pure (.err .Unknown)

/-- `Dec.range_len_if_known = range_len_dec` (Builtin.roc 16516–16517). -/
def Dec.range_len_if_known (lower upper step : Dec) (upper_bound : UpperBound) :
    RocM (Try U64 Unknown) :=
  range_len_dec lower upper step upper_bound

/-- `range_with_step` (Builtin.roc 27343–27353):
```roc
range_with_step = |lower, upper, step, upper_bound, direction|
  Num.Range.custom({
    lower, upper, step, upper_bound, direction,
    len_if_known: lower.range_len_if_known(upper, step, upper_bound),
  })
``` -/
def range_with_step (lower upper step : Dec) (upper_bound : UpperBound)
    (direction : Direction) : RocM Range := do
  let len ← Dec.range_len_if_known lower upper step upper_bound
  pure ⟨lower, upper, step, upper_bound, direction, len⟩

/-- `range_exclusive_to = |lower, upper| range_with_step(lower, upper, 1, Exclusive, To)`
(Builtin.roc 16522–16523). -/
def Dec.range_exclusive_to (lower upper : Dec) : RocM Range :=
  range_with_step lower upper Dec.one .Exclusive .To

/-- `range_inclusive_to = |lower, upper| range_with_step(lower, upper, 1, Inclusive, To)`
(Builtin.roc 16525–16526). -/
def Dec.range_inclusive_to (lower upper : Dec) : RocM Range :=
  range_with_step lower upper Dec.one .Inclusive .To

/-- `range_exclusive_from = |upper, lower| range_with_step(lower, upper, 1, Exclusive, From)`
(Builtin.roc 16528–16529). -/
def Dec.range_exclusive_from (upper lower : Dec) : RocM Range :=
  range_with_step lower upper Dec.one .Exclusive .From

/-- `range_inclusive_from = |upper, lower| range_with_step(lower, upper, 1, Inclusive, From)`
(Builtin.roc 16531–16532). -/
def Dec.range_inclusive_from (upper lower : Dec) : RocM Range :=
  range_with_step lower upper Dec.one .Inclusive .From

/-- `Range.step_by` (Builtin.roc 7131–7140):
```roc
step_by = |Range.{ lower, upper, upper_bound, direction, .. }, new_step|
  Range.{
    lower, upper, step: new_step, upper_bound, direction,
    len_if_known: lower.range_len_if_known(upper, new_step, upper_bound),
  }
``` -/
def Range.step_by (r : Range) (new_step : Dec) : RocM Range := do
  let len ← Dec.range_len_if_known r.lower r.upper new_step r.upper_bound
  pure ⟨r.lower, r.upper, new_step, r.upper_bound, r.direction, len⟩

/-- `range_nonnegative_rem` (Builtin.roc 27418–27435):
```roc
range_nonnegative_rem = |value, step| {
  raw = value.rem_by(step)
  if raw < 0 {
    match raw.plus_try(step) {
      Ok(normalized) => Ok(normalized)
      Err(Overflow) => Err(NoMore)
    }
  } else {
    Ok(raw)
  }
}
``` -/
def range_nonnegative_rem (value step : Dec) : RocM (Try Dec NoMore) := do
  let raw ← Dec.rem_by value step
  if Dec.is_lt raw Dec.zero then
    match Dec.plus_try raw step with
    | .ok normalized => pure (.ok normalized)
    | .err .Overflow => pure (.err .NoMore)
  else
    pure (.ok raw)

/-- `range_standard_last` (Builtin.roc 27441–27481):
```roc
range_standard_last = |lower, upper, step, upper_bound| {
  has_members = step > 0 and match upper_bound {
    Exclusive => lower < upper
    Inclusive => lower <= upper
  }
  if !has_members {
    Err(NoMore)
  } else {
    lower_rem = range_nonnegative_rem(lower, step)?
    upper_rem = range_nonnegative_rem(upper, step)?
    distance_rem = if upper_rem >= lower_rem {
      upper_rem - lower_rem
    } else {
      step - (lower_rem - upper_rem)
    }
    amount_below_upper = match upper_bound {
      Inclusive => distance_rem
      Exclusive => if (distance_rem == 0) step else distance_rem
    }
    match upper.minus_try(amount_below_upper) {
      Ok(last) => if (last >= lower) Ok(last) else Err(NoMore)
      Err(Overflow) => Err(NoMore)
    }
  }
}
``` -/
def range_standard_last (lower upper step : Dec) (upper_bound : UpperBound) :
    RocM (Try Dec NoMore) := do
  if !range_has_members lower upper step upper_bound then
    pure (.err .NoMore)
  else
    match ← range_nonnegative_rem lower step with
    | .err e => pure (.err e)
    | .ok lower_rem =>
      match ← range_nonnegative_rem upper step with
      | .err e => pure (.err e)
      | .ok upper_rem => do
        let distance_rem ←
          if Dec.is_gte upper_rem lower_rem then Dec.minus upper_rem lower_rem
          else do
            let d ← Dec.minus lower_rem upper_rem
            Dec.minus step d
        let amount_below_upper :=
          match upper_bound with
          | .Inclusive => distance_rem
          | .Exclusive => if Dec.is_eq distance_rem Dec.zero then step else distance_rem
        match Dec.minus_try upper amount_below_upper with
        | .ok last => pure (if Dec.is_gte last lower then .ok last else .err .NoMore)
        | .err .Overflow => pure (.err .NoMore)

/-- The seed of `range_iter_standard`: `[RangeAt(num), RangeDone]`. -/
inductive RangeState where
  | RangeAt (current : Dec)
  | RangeDone

/-- The seed `initial` computed by `range_iter_standard` (Builtin.roc 27502–27512). -/
def range_iter_initial (lower upper step : Dec) (upper_bound : UpperBound)
    (direction : Direction) : RocM RangeState :=
  match direction with
  | .To => pure (if Dec.is_gt step Dec.zero then .RangeAt lower else .RangeDone)
  | .From => do
    match ← range_standard_last lower upper step upper_bound with
    | .ok last => pure (.RangeAt last)
    | .err .NoMore => pure .RangeDone

/-- `range_iter_standard` (Builtin.roc 27488–27552):
```roc
range_iter_standard = |lower, upper, step, upper_bound, direction, len_if_known| {
  initial = match direction {
    To => if step > 0 { RangeAt(lower) } else { RangeDone }
    From => match range_standard_last(lower, upper, step, upper_bound) {
      Ok(last) => RangeAt(last)
      Err(NoMore) => RangeDone
    }
  }
  Iter.custom(
    initial,
    len_if_known,
    |state|
      match state {
        RangeDone => Err(NoMore)
        RangeAt(current) => match direction {
          To => {
            within_upper = match upper_bound {
              Exclusive => current < upper
              Inclusive => current <= upper
            }
            if step > 0 and within_upper {
              next_state = match current.plus_try(step) {
                Ok(next) => if (next > current) RangeAt(next) else RangeDone
                Err(Overflow) => RangeDone
              }
              Ok((current, next_state))
            } else {
              Err(NoMore)
            }
          }
          From => if step > 0 and current >= lower {
            next_state = if current == lower {
              RangeDone
            } else {
              match current.minus_try(step) {
                Ok(next) => if (next < current and next >= lower) RangeAt(next) else RangeDone
                Err(Overflow) => RangeDone
              }
            }
            Ok((current, next_state))
          } else {
            Err(NoMore)
          }
        }
      },
  )
}
```
`initial` is computed when `range_iter_standard` is called, so a crash there
(none is possible) would happen at the call. -/
def range_iter_standard (lower upper step : Dec) (upper_bound : UpperBound)
    (direction : Direction) (len_if_known : Try U64 Unknown) : RocM (Iter Dec) :=
  match range_iter_initial lower upper step upper_bound direction with
  | .error msg => .error msg
  | .ok initial =>
  .ok <| Iter.custom initial len_if_known fun state =>
    pure <| match state with
    | .RangeDone => .err .NoMore
    | .RangeAt current =>
      match direction with
      | .To =>
        let within_upper :=
          match upper_bound with
          | .Exclusive => Dec.is_lt current upper
          | .Inclusive => Dec.is_lte current upper
        if Dec.is_gt step Dec.zero && within_upper then
          let next_state :=
            match Dec.plus_try current step with
            | .ok next => if Dec.is_gt next current then .RangeAt next else .RangeDone
            | .err .Overflow => .RangeDone
          .ok (current, next_state)
        else .err .NoMore
      | .From =>
        if Dec.is_gt step Dec.zero && Dec.is_gte current lower then
          let next_state :=
            if Dec.is_eq current lower then .RangeDone
            else
              match Dec.minus_try current step with
              | .ok next =>
                if Dec.is_lt next current && Dec.is_gte next lower then .RangeAt next
                else .RangeDone
              | .err .Overflow => .RangeDone
          .ok (current, next_state)
        else .err .NoMore

/-- `Dec.range_iter = range_iter_standard` (Builtin.roc 16519–16520). -/
def Dec.range_iter (lower upper step : Dec) (upper_bound : UpperBound) (direction : Direction)
    (len_if_known : Try U64 Unknown) : RocM (Iter Dec) :=
  range_iter_standard lower upper step upper_bound direction len_if_known

/-- `Range.iter` (Builtin.roc 7145–7148):
```roc
iter = |Range.{ lower, upper, step, upper_bound, direction, len_if_known: known_len }|
  lower.range_iter(upper, step, upper_bound, direction, known_len)
``` -/
def Range.iter (r : Range) : RocM (Iter Dec) :=
  Dec.range_iter r.lower r.upper r.step r.upper_bound r.direction r.len_if_known

/-- The defunctionalized closures of `Dec.to`: `call start end` is the iterator
`Dec.to(start, end)` and `rangeDone` is `range_done()`. -/
inductive ToState where
  | call (start stop : Dec)
  | rangeDone

/-- `Dec.to` (Builtin.roc 17437–17457), with `iter_from_step` (27594–27598) and
`range_done` (27609–27613):
```roc
to = |start, end|
  iter_from_step(
    Err(Unknown),
    ||
      if start <= end {
        One({
          item: start,
          rest: match Dec.plus_try(start, 1.0) {
            Ok(next) => if next <= end { Dec.to(next, end) } else { range_done() }
            Err(Overflow) => range_done()
          },
        })
      } else {
        Done
      },
  )

range_done = || iter_from_step(Ok(0), || Done)
``` -/
def Dec.to (start stop : Dec) : Iter Dec where
  σ := ToState
  start := .call start stop
  len_if_known
    | .call _ _ => .err .Unknown
    | .rangeDone => .ok U64.zero
  step
    | .call start stop =>
      pure <|
        if Dec.is_lte start stop then
          .one start
            (match Dec.plus_try start Dec.one with
             | .ok next => if Dec.is_lte next stop then .call next stop else .rangeDone
             | .err .Overflow => .rangeDone)
        else .done
    | .rangeDone => pure .done

/-- `Dec.until` (Builtin.roc 17471–17485):
```roc
until = |start, end|
  Iter.custom(
    start,
    Err(Unknown),
    |current|
      if current < end {
        match Dec.plus_try(current, 1.0) {
          Ok(next) => Ok((current, next))
          Err(Overflow) => Ok((current, end))
        }
      } else {
        Err(NoMore)
      },
  )
``` -/
def Dec.until (start stop : Dec) : Iter Dec :=
  Iter.custom start (.err .Unknown) fun current =>
    pure <|
      if Dec.is_lt current stop then
        match Dec.plus_try current Dec.one with
        | .ok next => .ok (current, next)
        | .err .Overflow => .ok (current, stop)
      else .err .NoMore

/-- **Proposed fix** for `range_len_dec` (not Roc code). It computes the count
exactly on attos with integer division, and answers `Err(Unknown)` instead of
crashing when the count cannot be represented:
```roc
range_len_dec_fixed = |lower, upper, step, upper_bound| {
  has_members = step > 0 and match upper_bound {
    Exclusive => lower < upper
    Inclusive => lower <= upper
  }
  if !has_members {
    Ok(0)
  } else {
    l = Dec.to_attos(lower)
    u = Dec.to_attos(upper)
    s = Dec.to_attos(step)
    if u.minus_overflows(l) {
      Err(Unknown)
    } else {
      distance = u.minus_wrap(l)
      count_try = match upper_bound {
        Exclusive => I128.to_u64_try(I128.div_ceil_by(distance, s))
        Inclusive => match I128.to_u64_try(I128.div_floor_by(distance, s)) {
          Err(OutOfRange) => Err(OutOfRange)
          Ok(base) => base.plus_try(1)
        }
      }
      match count_try {
        Ok(len) => Ok(len)
        Err(_) => Err(Unknown)
      }
    }
  }
}
``` -/
def range_len_dec_fixed (lower upper step : Dec) (upper_bound : UpperBound) :
    RocM (Try U64 Unknown) := do
  if !range_has_members lower upper step upper_bound then
    pure (.ok U64.zero)
  else
    let l := Dec.to_attos lower
    let u := Dec.to_attos upper
    let s := Dec.to_attos step
    if I128.minus_overflows u l then
      pure (.err .Unknown)
    else
      let distance := I128.minus_wrap u l
      let count_try : Try U64 Unit ←
        match upper_bound with
        | .Exclusive => do
          let c ← I128.div_ceil_by distance s
          pure (match I128.to_u64_try c with
            | .ok n => .ok n
            | .err _ => .err ())
        | .Inclusive => do
          let f ← I128.div_floor_by distance s
          pure (match I128.to_u64_try f with
            | .err .OutOfRange => .err ()
            | .ok base =>
              match U64.plus_try base U64.one with
              | .ok n => .ok n
              | .err _ => .err ())
      match count_try with
      | .ok len => pure (.ok len)
      | .err _ => pure (.err .Unknown)

end RocDec


