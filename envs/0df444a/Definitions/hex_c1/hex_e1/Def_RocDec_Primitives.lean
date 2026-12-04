-- Prove2me | Definitions.hex_c1.hex_e1.Def_RocDec_Primitives
-- name    : RocDec_Primitives
-- status  : Definition
-- author  : @xuanji
-- created : 2026-12-04T12:04:12.920809+00:00
-- url     : https://prove2.me/theorems/c1e1a236-8dc1-5284-99d6-4fb0039a3e89
-- title:
--   Roc Dec model: specifications of the compiler-provided primitives
-- statement:
--   Specifications, given as Lean definitions, of the builtins that the Roc code of `Dec` calls but that are implemented in Zig (`src/builtins/dec.zig`, `src/builtins/num.zig`) at commit `21861f7`.
--
--   1. **Dec arithmetic.** For $a, b$ with attos $A, B$ and $S = 10^{18}$: `plus`, `minus` return $A \pm B$ and crash on overflow; `times` returns $\mathrm{tdiv}(AB, S)$ (the exact product truncated toward zero to a multiple of $10^{-18}$); `div_by` returns $\mathrm{tdiv}(AS, B)$ and crashes when $B = 0$ or the result is out of range; `div_trunc_by` truncates the quotient to a whole number; `rem_by` is the truncated remainder $\mathrm{tmod}(A, B)$; `negate` and `abs` crash only on the minimum value. Comparisons compare attos.
--   2. **Conversions.** `to_*_wrap` wraps the whole part $\mathrm{tdiv}(A, S)$ to the target width; `dec_to_*_try_unsafe` reports success exactly when the whole part fits the target type.
--   3. **I128 operations.** `plus_wrap`/`minus_wrap` wrap modulo $2^{128}$, `plus_overflows`/`minus_overflows` test representability, `times_try` returns `Err(Overflow)` when the product is out of range, `div_trunc_by`, `div_floor_by`, `div_ceil_by` round the quotient toward $0$, $-\infty$, $+\infty$ and crash on division by $0$ or overflow, `rem_by` is the truncated remainder, `is_odd` tests parity, and `to_*_try` checks the target range.
--   4. **U64.** `plus_try` returns `Err(Overflow)` above $2^{64}-1$.
--   5. **Uninterpreted primitives.** The square root, power and trigonometric builtins, string parsing (`dec_from_str_raw`, the prefix parsers, `dec_from_int_digits`, `dec_from_dec_digits`) and the `F32` conversion are fields of a structure `Prims`; every theorem quantifies over `P : Prims`.
--
--   **Trust assumption.** These definitions match the Zig implementation of the builtins; differential testing against `roc test` is the intended check.
-- source:
--   roc-lang/roc @ 21861f7, src/build/roc/Builtin.roc — https://github.com/roc-lang/roc/blob/21861f7/src/builtins/dec.zig

import Definitions.hex_db.hex_72.Def_RocDec_Basic

/-!
# Roc `Dec`: compiler-provided primitives

Specification-as-definition for the builtins that the Roc code of `Dec` calls
but that are implemented in Zig (`src/builtins/dec.zig`, `src/builtins/num.zig`)
or by the compiler (`roc-lang/roc` @ `21861f7`).

**Trust assumption.** These definitions match the Zig behaviour. Primitives
whose results are out of scope (trigonometry, `pow`, `sqrt`, string conversion
and parsing, hashing, `F32`) are left uninterpreted as fields of `Prims`.
-/

set_option linter.dupNamespace false

namespace RocDec

/-! ## Bounded-integer helpers -/

/-- Wrap an integer into `[-2^(w-1), 2^(w-1))` (two's complement truncation). -/
def wrapSigned (w : ℕ) (n : ℤ) : ℤ := Int.bmod n (2 ^ w)

/-- Wrap an integer into `[0, 2^w)`. -/
def wrapUnsigned (w : ℕ) (n : ℤ) : ℤ := n % (2 ^ w)

/-- Ceiling division on integers (`b ≠ 0`). -/
def intCeilDiv (a b : ℤ) : ℤ := -((-a).fdiv b)

/-! ## Dec primitives -/

namespace Dec

/-- `Dec.to_attos : Dec -> I128` (Builtin.roc 16306). -/
def to_attos (d : Dec) : I128 := ⟨d.attos, d.h.1, d.h.2⟩

/-- `Dec.from_attos : I128 -> Dec` (Builtin.roc 16316). -/
def from_attos (n : I128) : Dec := ⟨n.val, n.ge, n.lt⟩

/-- `Dec.is_eq` (Builtin.roc 16359). -/
def is_eq (a b : Dec) : Bool := decide (a.attos = b.attos)
/-- `Dec.is_gt` (Builtin.roc 16371). -/
def is_gt (a b : Dec) : Bool := decide (a.attos > b.attos)
/-- `Dec.is_gte` (Builtin.roc 16379). -/
def is_gte (a b : Dec) : Bool := decide (a.attos ≥ b.attos)
/-- `Dec.is_lt` (Builtin.roc 16387). -/
def is_lt (a b : Dec) : Bool := decide (a.attos < b.attos)
/-- `Dec.is_lte` (Builtin.roc 16395). -/
def is_lte (a b : Dec) : Bool := decide (a.attos ≤ b.attos)

/-- `dec_order_raw : Dec, Dec -> Num.RawOrder` (Builtin.roc 28609). -/
def dec_order_raw (a b : Dec) : RawOrder :=
  if a.attos < b.attos then .Before else if a.attos = b.attos then .Same else .After

/-- `Dec.negate` (Builtin.roc 16485; dec.zig `negate`): crashes on `lowest`. -/
def negate (a : Dec) : RocM Dec := Dec.ofAttosM "Decimal negation overflowed!" (-a.attos)

/-- `Dec.abs` (Builtin.roc 16494; dec.zig `abs`): crashes on `lowest`. -/
def abs (a : Dec) : RocM Dec := Dec.ofAttosM "Decimal absolute value overflowed!" (|a.attos|)

/-- `Dec.plus` (`+`, Builtin.roc 16500; dec.zig `add`): crashes on overflow. -/
def plus (a b : Dec) : RocM Dec := Dec.ofAttosM "Decimal addition overflowed!" (a.attos + b.attos)

/-- `Dec.minus` (`-`, Builtin.roc 16562; dec.zig `sub`): crashes on overflow. -/
def minus (a b : Dec) : RocM Dec :=
  Dec.ofAttosM "Decimal subtraction overflowed!" (a.attos - b.attos)

/-- `Dec.times` (`*`, Builtin.roc 16608; dec.zig `mul`): the exact product
`a·b` truncated toward zero to a multiple of `10⁻¹⁸`; crashes when that is out
of range. -/
def times (a b : Dec) : RocM Dec :=
  Dec.ofAttosM "Decimal multiplication overflowed!" ((a.attos * b.attos).tdiv scale)

/-- `Dec.div_by` (`/`, Builtin.roc 16696; dec.zig `div`): the exact quotient
`a/b` truncated toward zero to a multiple of `10⁻¹⁸`; crashes when `b = 0` or
the result is out of range. -/
def div_by (a b : Dec) : RocM Dec :=
  if b.attos = 0 then throw "Decimal division by 0!"
  else Dec.ofAttosM "Decimal division overflow!" ((a.attos * scale).tdiv b.attos)

/-- `Dec.div_trunc_by` (`//`, Builtin.roc 16705; dec.zig `divTruncC`): `div_by`
followed by `trunc`, which subtracts the signed fractional part with the checked
`sub` (it cannot overflow). -/
def div_trunc_by (a b : Dec) : RocM Dec := do
  let q ← div_by a b
  Dec.ofAttosM "Decimal subtraction overflowed!" ((q.attos.tdiv scale) * scale)

/-- `Dec.rem_by` (`%`, Builtin.roc 16723; dec.zig `rem`): truncated remainder of
the attos (sign of the dividend); crashes when `b = 0`. -/
def rem_by (a b : Dec) : RocM Dec :=
  if b.attos = 0 then throw "Decimal remainder by 0!"
  else Dec.ofAttosM "Decimal remainder overflowed!" (a.attos.tmod b.attos)

/-- `Dec.abs_diff` (Builtin.roc 16731): `|a - b|`, crashing when out of range. -/
def abs_diff (a b : Dec) : RocM Dec :=
  Dec.ofAttosM "Decimal abs_diff overflowed!" (|a.attos - b.attos|)

/-- The whole part of a `Dec`, truncated toward zero (dec.zig `toIntWrap`,
`toIntTry`: `divTrunc_i128(num, 10^18)`). -/
def wholeTrunc (d : Dec) : ℤ := d.attos.tdiv scale

/-- `Dec.to_iN_wrap` (dec.zig `toIntWrap`): the whole part, wrapped to `w` bits. -/
def to_signed_wrap (w : ℕ) (d : Dec) : Bnd (-2 ^ (w - 1)) (2 ^ (w - 1)) :=
  match Bnd.ofInt? (wrapSigned w (wholeTrunc d)) with
  | some b => b
  | none => ⟨0, by have : (0:ℤ) < 2 ^ (w - 1) := by positivity
                   omega, by positivity⟩

/-- `Dec.to_uN_wrap` (dec.zig `toIntWrap`): the whole part, wrapped to `w` bits. -/
def to_unsigned_wrap (w : ℕ) (d : Dec) : Bnd 0 (2 ^ w) :=
  match Bnd.ofInt? (wrapUnsigned w (wholeTrunc d)) with
  | some b => b
  | none => ⟨0, le_refl _, by positivity⟩

def to_i8_wrap : Dec → I8 := to_signed_wrap 8
def to_i16_wrap : Dec → I16 := to_signed_wrap 16
def to_i32_wrap : Dec → I32 := to_signed_wrap 32
def to_i64_wrap : Dec → I64 := to_signed_wrap 64
def to_u8_wrap : Dec → U8 := to_unsigned_wrap 8
def to_u16_wrap : Dec → U16 := to_unsigned_wrap 16
def to_u32_wrap : Dec → U32 := to_unsigned_wrap 32
def to_u64_wrap : Dec → U64 := to_unsigned_wrap 64
def to_u128_wrap : Dec → U128 := to_unsigned_wrap 128

end Dec

/-- The `{ success : U8, val_or_memory_garbage : item }` record returned by the
`dec_to_*_try_unsafe` builtins. The garbage value is left arbitrary: it is a
field that the spec of the builtin does not constrain. -/
structure TryUnsafe (α : Type) where
  success : U8
  val_or_memory_garbage : α

/-- `dec_to_*_try_unsafe` (Builtin.roc 28102–28118; dec.zig `toIntTry`): the
whole part (truncated toward zero) when it lies in `[lo, hi)`, `success = 1`;
otherwise `success = 0` and the value is `garbage`. -/
def dec_to_int_try_unsafe {lo hi : ℤ} (garbage : Bnd lo hi) (d : Dec) : TryUnsafe (Bnd lo hi) :=
  match Bnd.ofInt? (Dec.wholeTrunc d) with
  | some b => ⟨Bnd.lit 1, b⟩
  | none => ⟨Bnd.lit 0, garbage⟩

/-! ## I128 primitives -/

namespace I128

/-- `I128.plus_wrap` -/
def plus_wrap (a b : I128) : I128 :=
  match Bnd.ofInt? (wrapSigned 128 (a.val + b.val)) with
  | some r => r
  | none => a
/-- `I128.plus_overflows` -/
def plus_overflows (a b : I128) : Bool := !decide (InI128 (a.val + b.val))
/-- `I128.minus_wrap` -/
def minus_wrap (a b : I128) : I128 :=
  match Bnd.ofInt? (wrapSigned 128 (a.val - b.val)) with
  | some r => r
  | none => a
/-- `I128.minus_overflows` -/
def minus_overflows (a b : I128) : Bool := !decide (InI128 (a.val - b.val))

/-- Checked `+` on `I128` (crashes on overflow). -/
def plus (a b : I128) : RocM I128 := Bnd.ofIntM "Integer addition overflowed!" (a.val + b.val)
/-- Checked `-` on `I128` (crashes on overflow). -/
def minus (a b : I128) : RocM I128 :=
  Bnd.ofIntM "Integer subtraction overflowed!" (a.val - b.val)
/-- Checked `*` on `I128` (crashes on overflow). -/
def times (a b : I128) : RocM I128 :=
  Bnd.ofIntM "Integer multiplication overflowed!" (a.val * b.val)

/-- `I128.times_try` -/
def times_try (a b : I128) : Try I128 Overflow :=
  match Bnd.ofInt? (a.val * b.val) with
  | some r => .ok r
  | none => .err .Overflow

/-- `I128.div_trunc_by`: quotient rounded toward zero; crashes when `b = 0` or
the quotient overflows. -/
def div_trunc_by (a b : I128) : RocM I128 :=
  if b.val = 0 then throw "Integer division by 0!"
  else Bnd.ofIntM "Integer division overflowed!" (a.val.tdiv b.val)

/-- `I128.div_floor_by`: quotient rounded toward `-∞`. -/
def div_floor_by (a b : I128) : RocM I128 :=
  if b.val = 0 then throw "Integer division by 0!"
  else Bnd.ofIntM "Integer division overflowed!" (a.val.fdiv b.val)

/-- `I128.div_ceil_by`: quotient rounded toward `+∞`. -/
def div_ceil_by (a b : I128) : RocM I128 :=
  if b.val = 0 then throw "Integer division by 0!"
  else Bnd.ofIntM "Integer division overflowed!" (intCeilDiv a.val b.val)

/-- `I128.rem_by`: truncated remainder (sign of the dividend). -/
def rem_by (a b : I128) : RocM I128 :=
  if b.val = 0 then throw "Integer remainder by 0!"
  else Bnd.ofIntM "Integer remainder overflowed!" (a.val.tmod b.val)

/-- `I128.abs`: crashes on the minimum value. -/
def abs (a : I128) : RocM I128 := Bnd.ofIntM "Integer absolute value overflowed!" (|a.val|)

/-- `I128.is_odd` -/
def is_odd (a : I128) : Bool := decide (a.val % 2 ≠ 0)

/-- `I128.to_*_try`: `Ok` when the value is in range of the target type. -/
def to_int_try {lo hi : ℤ} (a : I128) : Try (Bnd lo hi) OutOfRange :=
  match Bnd.ofInt? a.val with
  | some r => .ok r
  | none => .err .OutOfRange

def to_i8_try : I128 → Try I8 OutOfRange := to_int_try
def to_i16_try : I128 → Try I16 OutOfRange := to_int_try
def to_i32_try : I128 → Try I32 OutOfRange := to_int_try
def to_i64_try : I128 → Try I64 OutOfRange := to_int_try
def to_u8_try : I128 → Try U8 OutOfRange := to_int_try
def to_u16_try : I128 → Try U16 OutOfRange := to_int_try
def to_u32_try : I128 → Try U32 OutOfRange := to_int_try
def to_u64_try : I128 → Try U64 OutOfRange := to_int_try
def to_u128_try : I128 → Try U128 OutOfRange := to_int_try

end I128

/-! ## U64 primitives -/

namespace U64

/-- `U64.plus_try` -/
def plus_try (a b : U64) : Try U64 Overflow :=
  match Bnd.ofInt? (a.val + b.val) with
  | some r => .ok r
  | none => .err .Overflow

end U64

/-! ## Uninterpreted primitives

The accuracy of these builtins, and the internals of string formatting and
parsing, are out of scope: they are parameters of the model. -/

/-- The out-of-scope compiler builtins used by `Dec`. -/
structure Prims : Type 1 where
  /-- `dec_sqrt_unsafe` on a non-negative argument (dec.zig `decSqrtNonNegative`). -/
  dec_sqrt_unsafe : Dec → Dec
  /-- `dec_pow_unsafe` (may crash). -/
  dec_pow_unsafe : Dec → Dec → RocM Dec
  /-- `dec_sin_unsafe` -/
  dec_sin_unsafe : Dec → Dec
  /-- `dec_cos_unsafe` -/
  dec_cos_unsafe : Dec → Dec
  /-- `dec_tan_unsafe` (may crash). -/
  dec_tan_unsafe : Dec → RocM Dec
  /-- `dec_asin_unsafe` (may crash). -/
  dec_asin_unsafe : Dec → RocM Dec
  /-- `dec_acos_unsafe` (may crash). -/
  dec_acos_unsafe : Dec → RocM Dec
  /-- `dec_atan_unsafe` (may crash). -/
  dec_atan_unsafe : Dec → RocM Dec
  /-- `dec_atan2_unsafe(y, x)` (may crash). -/
  dec_atan2_unsafe : Dec → Dec → RocM Dec
  /-- `dec_from_str_raw : Str -> Try(Dec, {})` -/
  dec_from_str_raw : String → Try Dec Unit
  /-- `dec_from_str_prefix_raw : Str -> { err : U8, rest : Str, value : Dec }` -/
  dec_from_str_prefix_raw : String → U8 × String × Dec
  /-- `dec_from_utf8_prefix_raw : List(U8) -> { err : U8, rest : List(U8), value : Dec }` -/
  dec_from_utf8_prefix_raw : List U8 → U8 × List U8 × Dec
  /-- `dec_from_int_digits : List(U8) -> Try(Dec, [OutOfRange])` -/
  dec_from_int_digits : List U8 → Try Dec OutOfRange
  /-- `dec_from_dec_digits : (List(U8), List(U8)) -> Try(Dec, [OutOfRange])` -/
  dec_from_dec_digits : List U8 × List U8 → Try Dec OutOfRange
  /-- Roc's `F32` -/
  F32 : Type
  /-- `dec_to_f32_try_unsafe` -/
  dec_to_f32_try_unsafe : Dec → TryUnsafe F32

end RocDec


