-- Prove2me | Definitions.hex_1b.hex_1a.Def_Helfgott_PZL1_1
-- name    : Helfgott_PZL1_1
-- status  : Definition
-- author  : @Barry_Wu
-- created : 2026-12-12T07:55:51.807708+00:00
-- url     : https://prove2.me/theorems/1b1a4b04-ed2c-56a7-a44d-e76b86552df2
-- title:
--   Helfgott_PZL1_1 PsiFinite certificate chunk
-- statement:
--   Kernel-checked numeric certificate chunk of the PsiFinite psi(x) finite bound.
-- source:
--   RSBounds/PsiFinite (Ramaré Acta Arith. 159 (2013) eq. 3.2), split into chunks

import Mathlib
import Definitions.hex_12.hex_7d.Def_Helfgott_PZL0_1
import Definitions.hex_80.hex_1c.Def_Helfgott_PZL0_2
set_option maxHeartbeats 800000
set_option maxRecDepth 200000

/- === RSBounds.PsiFinite.Kernel === -/

/-!
# A kernel-evaluable segment checker for ψ enclosures

`checkSegK num den lo w B s` sieves the odd numbers `lo, lo+2, …, lo+2(L-1)`
with `L = 2^w * B`, counts the primes in each of the `B` blocks of `2^w` bits,
enumerates the proper prime powers of the segment, and walks the blocks
`[A, A + 2^(w+1)]`, `A = lo - 1 + 2^(w+1) k`. It keeps integer enclosures,
at scale `D = 10^30`, of `ψ(A)` and of `log A`, and checks at each block the two
directed guards of `PsiSieveBlockReduction.psi_block_abs_le_of_guards`. It
returns the enclosures at the segment's right end, or `none` if any check fails.

Everything here is meant to be *evaluated by the kernel* (`decide +kernel`).
The definitions therefore

* use the raw recursors `Nat.rec`, `List.rec`, `Bool.rec`, `Option.rec`
  (structural recursion compiles to `brecOn`, which the kernel reduces several
  times more slowly), and are `noncomputable` for that reason;
* call `Nat.add`, `Nat.land`, … directly, which the kernel evaluates with GMP;
* branch with `Bool.rec` at the call site and force each new bitset with
  `Nat.beq _ 0` before passing it on, so that accumulators stay evaluated
  literals rather than growing chains of redexes;
* wrap recursive calls in `brk`, which returns control to the kernel's
  `whnf` loop and keeps its recursion depth bounded.

Whole-segment bitsets are built with O(log) word-parallel operations per base
prime (`repK`, doubling a comb) and counted with SWAR (`swarK`); no bit is
touched individually.

This module does not import Mathlib. Its soundness is proved in
`PsiFinite.Soundness`.
-/

namespace PsiFinite

universe u

/-- The identity. Wrapping a recursive call in `brk` makes the kernel go
through a δ-step of its `whnf` loop, so evaluation does not recurse. -/
def brk {α : Sort u} (x : α) : α := x

/-- The fixed-point scale of all enclosures. -/
def D : Nat := 1000000000000000000000000000000

/-- `basePrimes` covers every odd prime `p` with `p*p ≤ baseCover`. -/
def baseCover : Nat := 10000000000

/-- Enclosures at a block end: `plo ≤ D ψ(A) ≤ phi`, `llo ≤ D log A ≤ lhi`. -/
structure St where
  plo : Nat
  phi : Nat
  llo : Nat
  lhi : Nat
deriving Repr, DecidableEq

/-! ### Non-recursive arithmetic, shared with the compiled generator -/

/-- Lower bound for `D log(1 + h/A)`: three terms of the `artanh` series in
`y = h/(2A+h)`, each rounded down. -/
def logIncLo (A h : Nat) : Nat :=
  let q := 2 * A + h
  2 * D * h / q + 2 * D * h ^ 3 / (3 * q ^ 3) + 2 * D * h ^ 5 / (5 * q ^ 5)

/-- Upper bound for `D log(1 + h/A)`: the same terms rounded up, plus a bound
for the tail `2 y^7 / (7 (1 - y^2))`. -/
def logIncHi (A h : Nat) : Nat :=
  let q := 2 * A + h
  logIncLo A h + 2 * D * h ^ 7 / (7 * q ^ 5 * (4 * A * (A + h))) + 4

/-- The integer form of `SignedEndpointSafe point D num den (up - point*D)`. -/
def guardUp (num den point up : Nat) : Bool :=
  Nat.ble up (point * D) ||
    Nat.ble ((up - point * D) * (up - point * D) * (den * den))
      (num * num * point * (D * D))

/-- The integer form of `SignedEndpointSafe point D num den (point*D - low)`. -/
def guardLow (num den point low : Nat) : Bool :=
  Nat.ble (point * D) low ||
    Nat.ble ((point * D - low) * (point * D - low) * (den * den))
      (num * num * point * (D * D))

/-- One block `[A, A+h]` with `c` primes and prime-power contributions
`ppLo ≤ D Σ Λ(p^k) ≤ ppHi`. -/
def blockStep (num den A h c ppLo ppHi : Nat) (s : St) : Option St :=
  let lhi' := s.lhi + logIncHi A h
  let plo' := s.plo + c * s.llo + ppLo
  let phi' := s.phi + c * lhi' + ppHi
  bif guardUp num den A phi' && guardLow num den (A + h) s.plo then
    some ⟨plo', phi', s.llo + logIncLo A h, lhi'⟩
  else none

/-! ### Kernel-evaluated recursion -/

/-- `repK k x s` is the OR of `x <<< (s*t)` for `t < 2^k`, when `x < 2^s`. -/
noncomputable def repK (k : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ ih x s =>
      let y := Nat.lor x (Nat.shiftLeft x s)
      brk (ih y (Nat.add s s))) k

/-- The first index `j` with `lo + 2j ≡ 0 (mod d)` and `lo + 2j ≥ d*d`, for odd
`d` and odd `lo`. -/
def startPos (lo d : Nat) : Nat :=
  bif Nat.ble lo (Nat.mul d d) then Nat.div (Nat.sub (Nat.mul d d) lo) 2
  else Nat.mod (Nat.mul (Nat.mod (Nat.sub d (Nat.mod lo d)) d) (Nat.div (Nat.add d 1) 2)) d

/-- The comb of the multiples of `d` (at least `d*d`) among the `L` bits. Bits
of index `≥ L` may also be set. -/
noncomputable def combK (lo L d : Nat) : Nat :=
  let j0 := startPos lo d
  Bool.rec 0
    (repK (Nat.succ (Nat.log2 (Nat.div (Nat.sub (Nat.sub L 1) j0) d))) (Nat.shiftLeft 1 j0) d)
    (Nat.blt j0 L)

/-- Pairs `(d^j, j)` with `d^j ≤ top`, starting from `q = d^j`, put in front of `E`. -/
noncomputable def powsUpK (fuel : Nat) :
    Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (fun _ _ _ _ E => E)
    (fun _ ih d q j top E =>
      Bool.rec E ((q, j) :: ih d (Nat.mul q d) (Nat.succ j) top E) (Nat.ble q top)) fuel

/-- Pairs `(d^j, j)` with `lo ≤ d^j ≤ top`, from `q = d^j`, put in front of `E`. -/
noncomputable def powsK (fuel : Nat) :
    Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat) :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat → Nat → Nat → List (Nat × Nat) → List (Nat × Nat))
    (fun _ _ _ _ _ E => E)
    (fun _ ih d q j lo top E =>
      Bool.rec (powsUpK 64 d q j top E) (ih d (Nat.mul q d) (Nat.succ j) lo top E)
        (Nat.blt q lo)) fuel

/-- Walk the increasing list of odd base primes while `d*d ≤ hi`: OR the combs
into the composite mask and collect the prime powers `(d^j, j)`, `j ≥ 2`, in
`[lo, top]`. -/
noncomputable def sieveK (lo L hi top : Nat) (l : List Nat) :
    Nat → List (Nat × Nat) → Nat × List (Nat × Nat) :=
  List.rec (motive := fun _ => Nat → List (Nat × Nat) → Nat × List (Nat × Nat))
    (fun acc E => (acc, E))
    (fun d _ ih acc E =>
      Bool.rec (acc, E)
        (let acc' := Nat.lor acc (combK lo L d)
         let E' := powsK 64 d (Nat.mul d d) 2 lo top E
         Bool.rec (brk (ih acc' E')) (brk (ih 0 E')) (Nat.beq acc' 0))
        (Nat.ble (Nat.mul d d) hi)) l

/-- `w` SWAR rounds, from fields of width `2^r`: afterwards each field of width
`2^(r+w)` holds the number of set bits of `x` in it. -/
noncomputable def swarK (L : Nat) (w : Nat) : Nat → Nat → Nat :=
  Nat.rec (motive := fun _ => Nat → Nat → Nat) (fun x _ => x)
    (fun _ ih x r =>
      let s := Nat.shiftLeft 1 r
      let M := repK (Nat.succ (Nat.log2 (Nat.shiftRight L (Nat.succ r))))
        (Nat.sub (Nat.shiftLeft 1 s) 1) (Nat.add s s)
      let x' := Nat.add (Nat.land x M) (Nat.land (Nat.shiftRight x s) M)
      Bool.rec (brk (ih x' (Nat.succ r))) (brk (ih 0 (Nat.succ r))) (Nat.beq x' 0)) w

/-- Prime-power contributions to the block `(A, A']`: `Σ ⌊llo/j⌋` and
`Σ (⌊lhi/j⌋ + 1)` over the pairs `(m, j)` of `E` with `A < m ≤ A'`. -/
noncomputable def ppK (A A' llo lhi : Nat) (E : List (Nat × Nat)) : Nat → Nat → Nat × Nat :=
  List.rec (motive := fun _ => Nat → Nat → Nat × Nat) (fun a b => (a, b))
    (fun e _ ih a b =>
      Bool.rec (ih a b)
        (ih (Nat.add a (Nat.div llo e.2)) (Nat.add b (Nat.succ (Nat.div lhi e.2))))
        (Bool.and (Nat.blt A e.1) (Nat.ble e.1 A'))) E

/-- The block walk. `Y` holds the block counts in fields of width `W`; `h = 2W`. -/
noncomputable def blockLoopK (num den h W mask : Nat) (E : List (Nat × Nat)) (B : Nat) :
    Nat → Nat → St → Option St :=
  Nat.rec (motive := fun _ => Nat → Nat → St → Option St) (fun _ _ s => some s)
    (fun _ ih A Y s =>
      let pp := ppK A (Nat.add A h) s.llo (Nat.add s.lhi (logIncHi A h)) E 0 0
      Option.rec none (fun s' => brk (ih (Nat.add A h) (Nat.shiftRight Y W) s'))
        (blockStep num den A h (Nat.land Y mask) pp.1 pp.2 s)) B

/-- The segment check. `s` encloses `ψ(lo-1)` and `log(lo-1)`. -/
noncomputable def checkSegK (num den lo w B : Nat) (s : St) : Option St :=
  let W := Nat.shiftLeft 1 w
  let L := Nat.mul W B
  let top := Nat.sub (Nat.add lo (Nat.mul 2 L)) 1
  let all := Nat.sub (Nat.shiftLeft 1 L) 1
  let r := sieveK lo L (Nat.sub top 1) top basePrimes 0 (powsK 64 2 4 2 lo top [])
  let X := Nat.xor all (Nat.land r.1 all)
  Bool.rec none
    (blockLoopK num den (Nat.mul 2 W) W (Nat.sub (Nat.shiftLeft 1 W) 1) r.2 B
      (Nat.sub lo 1) (swarK L w X 0) s)
    (Bool.and (Bool.and (Nat.beq (Nat.mod lo 2) 1) (Nat.ble 3 lo)) (Nat.ble top baseCover))

end PsiFinite


/- === RSBounds.PsiSieveBlockReduction === -/

/-!
# Cross-endpoint certificates for blocks containing prime-power jumps

An upper enclosure of psi at the right endpoint and a lower enclosure at
the left endpoint control the whole block, provided the two directed
cross-checks hold. No prime-power-free gap hypothesis is required.

The proof reuses the normalized-error monotonicity already formalized in
`PsiSieveEndpointReduction.constant_gap_abs_le`: for each x, take the
nonnegative constant C = psi(x), then bound C by monotonicity of psi.
This module proves a certificate reduction, not a numerical sieve campaign.
-/

namespace TernaryGoldbach.RSBounds.PsiSieveBlockReduction

open PsiSieveEndpointReduction

/-- Two cross-endpoint checks control every real point of a closed block,
including all prime-power jumps inside it. -/
theorem psi_block_abs_le {a b x k : ℝ}
    (ha : 0 < a) (hax : a ≤ x) (hxb : x ≤ b)
    (hupper : Chebyshev.psi b - a ≤ k * Real.sqrt a)
    (hlower : b - Chebyshev.psi a ≤ k * Real.sqrt b) :
    |Chebyshev.psi x - x| ≤ k * Real.sqrt x := by
  apply constant_gap_abs_le ha hax hxb (Chebyshev.psi_nonneg x)
  · exact (sub_le_sub_right (Chebyshev.psi_mono hxb) a).trans hupper
  · exact (sub_le_sub_left (Chebyshev.psi_mono hax) b).trans hlower

/-- Exact integer guards for a block. The upper enclosure is evaluated at b
but checked against a; the lower enclosure is evaluated at a but checked
against b. The scale and positive rational coefficient are arbitrary. -/
theorem psi_block_abs_le_of_guards
    {a b lowerAtA upperAtB scaleN numerator denominator : ℕ} {x : ℝ}
    (ha : 0 < a) (hscale : 0 < scaleN)
    (hnum : 0 < numerator) (hden : 0 < denominator)
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hlowerA : (lowerAtA : ℝ) / scaleN ≤ Chebyshev.psi a)
    (hupperB : Chebyshev.psi b ≤ (upperAtB : ℝ) / scaleN)
    (hupper : SignedEndpointSafe a scaleN numerator denominator
      ((upperAtB : ℤ) - (a : ℤ) * scaleN))
    (hlower : SignedEndpointSafe b scaleN numerator denominator
      ((b : ℤ) * scaleN - lowerAtA)) :
    |Chebyshev.psi x - x| ≤
      ((numerator : ℝ) / denominator) * Real.sqrt x := by
  have hu := upperEndpointSafe_real_generic hscale hnum hden hupper
  have hl := lowerEndpointSafe_real_generic hscale hnum hden hlower
  apply psi_block_abs_le (by exact_mod_cast ha) hax hxb
  · exact (sub_le_sub_right hupperB (a : ℝ)).trans hu
  · exact (sub_le_sub_left hlowerA (b : ℝ)).trans hl

/-- The 4/5 specialization used for the proposed finite sqrt-error campaign. -/
theorem psi_block_abs_le_four_fifths_of_guards
    {a b lowerAtA upperAtB scaleN : ℕ} {x : ℝ}
    (ha : 0 < a) (hscale : 0 < scaleN)
    (hax : (a : ℝ) ≤ x) (hxb : x ≤ (b : ℝ))
    (hlowerA : (lowerAtA : ℝ) / scaleN ≤ Chebyshev.psi a)
    (hupperB : Chebyshev.psi b ≤ (upperAtB : ℝ) / scaleN)
    (hupper : SignedEndpointSafe a scaleN 4 5
      ((upperAtB : ℤ) - (a : ℤ) * scaleN))
    (hlower : SignedEndpointSafe b scaleN 4 5
      ((b : ℤ) * scaleN - lowerAtA)) :
    |Chebyshev.psi x - x| ≤ (4 / 5 : ℝ) * Real.sqrt x := by
  simpa only [Nat.cast_ofNat] using psi_block_abs_le_of_guards ha hscale
    (by norm_num : 0 < (4 : ℕ)) (by norm_num : 0 < (5 : ℕ))
    hax hxb hlowerA hupperB hupper hlower

end TernaryGoldbach.RSBounds.PsiSieveBlockReduction


