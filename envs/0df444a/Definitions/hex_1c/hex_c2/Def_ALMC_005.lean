-- Prove2me | Definitions.hex_1c.hex_c2.Def_ALMC_005
-- name    : ALMC_005
-- status  : Definition
-- author  : @Shuze Chen
-- created : 2026-11-28T14:33:10.649808+00:00
-- url     : https://prove2.me/theorems/1cc27fd2-7a6e-55eb-b68d-6158b8a619e4
-- title:
--   Almost-linear modular composition library, part 005
-- statement:
--   Part `ALMC_005` of the formal library behind the uniform almost-linear modular-composition circuits (Zhou--Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings, Theorem 1.1): the authors' division-free arithmetic and almost-linear modular-composition Lean developments (ported to this Mathlib), flat platform circuits, postfix circuit programs and their polynomial-time generation, and computable mirrors of the circuit builders. It contains the modules `Solutions.DF.Fourier.TernaryRoots` in dependency order, each wrapped in its own section; it imports `Definitions.Def_ALMC_001`.
-- source:
--   Y. Zhou and M. Wang, Almost-Linear Modular Composition over Arbitrary Commutative Rings (Theorem 1.1); authors' Lean repositories almost-linear-modular-composition-lean and division-free-arithmetic-lean (Apache-2.0); modules listed in the description

import Definitions.hex_8a.hex_88.Def_ALMC_001

section
namespace DivisionFree.Fourier
theorem ternaryCyclotomicRoot_relation {R : Type*} [CommRing R]
    (q : ℕ) (hq : 0 < q) :
    1 + cyclotomicCharacter R (3 ^ q) ((3 ^ (q - 1) : ℕ) : ZMod (3 ^ q)) +
      (cyclotomicCharacter R (3 ^ q) ((3 ^ (q - 1) : ℕ) : ZMod (3 ^ q))) ^ 2 = 0 := by
  letI : NeZero (3 ^ q) := ⟨by positivity⟩
  have hqexp : q - 1 + 1 = q := Nat.sub_add_cancel (by omega)
  have hgeom := cyclotomicRoot_geom_sum (R := R) 3 (q - 1) Nat.prime_three
  rw [hqexp] at hgeom
  have hgeom' :
      1 + cyclotomicRoot R (3 ^ q) ^ (3 ^ (q - 1)) +
        (cyclotomicRoot R (3 ^ q) ^ (3 ^ (q - 1))) ^ 2 = 0 := by
    simpa [Fin.sum_univ_three, pow_mul] using hgeom
  have hchar : cyclotomicCharacter R (3 ^ q)
      ((3 ^ (q - 1) : ℕ) : ZMod (3 ^ q)) =
      cyclotomicRoot R (3 ^ q) ^ (3 ^ (q - 1)) := by
    unfold cyclotomicCharacter
    rw [AddChar.zmodChar_apply']
  calc
    1 + cyclotomicCharacter R (3 ^ q)
          ((3 ^ (q - 1) : ℕ) : ZMod (3 ^ q)) +
        (cyclotomicCharacter R (3 ^ q)
          ((3 ^ (q - 1) : ℕ) : ZMod (3 ^ q))) ^ 2 =
      1 + cyclotomicRoot R (3 ^ q) ^ (3 ^ (q - 1)) +
        (cyclotomicRoot R (3 ^ q) ^ (3 ^ (q - 1))) ^ 2 := by rw [hchar]
    _ = 0 := hgeom'
theorem ternaryRootIndex_mul {q r : ℕ} (hrq : r + 1 ≤ q) :
    3 ^ r • ((3 ^ (q - (r + 1)) : ℕ) : ZMod (3 ^ q)) =
      ((3 ^ (q - 1) : ℕ) : ZMod (3 ^ q)) := by
  calc
    3 ^ r • ((3 ^ (q - (r + 1)) : ℕ) : ZMod (3 ^ q)) =
        ((3 ^ r * 3 ^ (q - (r + 1)) : ℕ) : ZMod (3 ^ q)) := by
          rw [nsmul_eq_mul, ← Nat.cast_mul]
    _ = ((3 ^ (r + (q - (r + 1))) : ℕ) : ZMod (3 ^ q)) := by
          rw [← pow_add]
    _ = ((3 ^ (q - 1) : ℕ) : ZMod (3 ^ q)) := by
          have hexp : r + (q - (r + 1)) = q - 1 := by omega
          rw [hexp]
end DivisionFree.Fourier
end


