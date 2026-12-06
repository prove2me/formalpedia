-- Prove2me | Definitions.hex_92.hex_ea.Def_SscResidues
-- name    : SscResidues
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:02.804854+00:00
-- url     : https://prove2.me/theorems/92ea8468-8f73-5dd7-a860-1a5ffde6d64c
-- title:
--   Exact finite-precision residues of rational coordinates
-- statement:
--   Integral two-adic rationals have a residue homomorphism at every precision. Modular numerator and denominator arithmetic gives a concrete implementation of that map.

import Definitions.hex_be.hex_ed.Def_SscLocalJets
import Mathlib.NumberTheory.Padics.RingHoms

namespace Ssc.D1

/-- Embed rationals with odd denominator in the ring of 2-adic integers. -/
noncomputable def intoPadic : dyadicIntegers →+* ℤ_[2] :=
  ((Rat.castHom ℚ_[2]).comp dyadicIntegers.subtype).codRestrict (PadicInt.subring 2) (by
    intro x
    change ‖((x.val : ℚ) : ℚ_[2])‖ ≤ 1
    rw [← Padic.padicNormE.is_norm,padicNormE.eq_padic_norm']
    exact_mod_cast x.property)

/-- Exact reduction of an integral rational, at any number of bits, including zero. -/
noncomputable def residueHom (p : ℕ) : dyadicIntegers →+* ZMod (2^p) :=
  (PadicInt.toZModPow p).comp intoPadic

/-- Evaluate a rational residue by modular numerator and denominator operations. -/
def rationalResidue (p : ℕ) (x : ℚ) : ZMod (2^p) :=
  (x.num : ZMod (2^p)) * (x.den : ZMod (2^p))⁻¹

/-- Both arguments are integral at two and their modular arithmetic gives identical bits. -/
def sameResidue (p : ℕ) (x y : ℚ) : Prop :=
  x ∈ dyadicIntegers ∧ y ∈ dyadicIntegers ∧ rationalResidue p x=rationalResidue p y

def nodePrecision {a : ℕ} (u M p : ℕ) (t : Grid a) : ℕ :=
  p + 8*((3*M+u-1)/u)*2^(a-gridLevel t) + 8*M*(a+1)

/-- Take the least nonnegative representatives of exactly the supplied jet coefficients. -/
noncomputable def jetFromResidues {s : ℕ} (order : ℕ) (data : ℕ → ZMod (2^s)) : Polynomial ℚ :=
  (Finset.range order).sum (fun k => Polynomial.monomial k ((data k).val:ℚ))

/-- The reconstruction receives finite residues at the precision of each node and returns
a residue at the output precision. Its intermediate rational arithmetic is exact. -/
noncomputable def recoverResidues {a : ℕ} (u M p : ℕ) (rep : Grid a → ℤ)
    (data : ∀ t : Grid a, ℕ → ZMod (2^nodePrecision u M p t)) : ZMod (2^p) :=
  let h := (3*M+u-1)/u
  rationalResidue p (recoverLocalJets rep u h (fun t => jetFromResidues (h*(u-gridLevel t)) (data t)))

end Ssc.D1


