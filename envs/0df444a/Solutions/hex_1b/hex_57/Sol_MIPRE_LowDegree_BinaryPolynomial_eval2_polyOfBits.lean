-- Prove2me | solution 1 for MIPRE.LowDegree.BinaryPolynomial.eval2_polyOfBits
-- status  : ACCEPTED   (prove)
-- author  : @thomasvidick
-- created : 2026-10-17T00:45:44.284986+00:00
-- url     : https://prove2.me/submissions/53dec67d-13fe-4b07-a480-8df240e45193

/-
Copyright (c) 2026 MIPRE contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
/- Generated for Prove2Me from vidick/MIPRE-formalization@70cbf1c, MIPRE/Foundations/LowDegree/BinaryPolynomial.lean (solution of MIPRE.LowDegree.BinaryPolynomial.eval2_polyOfBits);
   produced mechanically by prove2me/tools/gen.py, never edited by hand. -/

import Mathlib.Algebra.CharP.Two
import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Algebra.MvPolynomial.Degrees
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Algebra.Polynomial.Monic
import Mathlib.Data.List.Basic
import Mathlib.Data.Nat.Bits
import Mathlib.Data.Nat.Notation
import Mathlib.Data.Nat.Size
import Mathlib.Data.ZMod.Basic
import Definitions.hex_30.hex_5e.Def_MIPRE_Foundations_Cost_Basic_B
import Definitions.hex_90.hex_3c.Def_MIPRE_Foundations_Cost_Encoding_B
import Definitions.hex_f2.hex_7d.Def_MIPRE_Foundations_Cost_PolyTime
import Definitions.hex_cf.hex_16.Def_MIPRE_Foundations_Cost_Closure
import Definitions.hex_f4.hex_e2.Def_MIPRE_Foundations_Cost_Loops_B
import Definitions.hex_a4.hex_df.Def_MIPRE_Foundations_Cost_Fold
import Definitions.hex_c7.hex_51.Def_MIPRE_Foundations_LowDegree_Encoding
import Definitions.hex_91.hex_32.Def_MIPRE_Foundations_LowDegree_BinaryRepresentation
import Definitions.hex_c4.hex_67.Def_MIPRE_Foundations_LowDegree_BinaryPolynomial

/-! Helper declarations, pasted verbatim from the source modules with their
namespace and `open` context, each used only by proofs, interleaved with the
attribute commands of those modules at their source positions. -/
namespace MIPRE.LowDegree.BinaryPolynomial
section
open Cost
/-- The polynomial used by Shoup's contract reads the same coefficient bits. -/
theorem coeff_polyOfBits (l : BitStr) (i : ℕ) :
    (polyOfBits l).coeff i = ofBool (l.getD i false) := by
  simp only [polyOfBits, Polynomial.finsetSum_coeff, Polynomial.coeff_monomial]
  rw [Finset.sum_ite_eq']
  by_cases hi : i < l.length
  · simp [hi, ofBool]
  · simp [hi, ofBool, List.getD_eq_getElem?_getD]
end
end MIPRE.LowDegree.BinaryPolynomial

namespace MIPRE.LowDegree.BinaryPolynomial
section
open Cost
theorem polyOfBits_cons (b : Bool) (l : BitStr) :
    polyOfBits (b :: l) = Polynomial.C (ofBool b) + Polynomial.X * polyOfBits l := by
  ext i
  cases i <;> simp [coeff_polyOfBits, Polynomial.coeff_X_mul]
end
end MIPRE.LowDegree.BinaryPolynomial

/-! The uploaded declaration as `solution` (a root name declared inside the source's
namespace, so that names resolve as they do in the source). -/
namespace MIPRE.LowDegree.BinaryPolynomial
open Cost
variable {R : Type*} [CommRing R]
theorem _root_.solution (f : ZMod 2 →+* R) (z : R) (l : BitStr) :
    (polyOfBits l).eval₂ f z = evalBits z l := by
  induction l with
  | nil => simp [polyOfBits]
  | cons b l ih =>
    rw [polyOfBits_cons]
    cases b <;> simp [Polynomial.eval₂_add, Polynomial.eval₂_mul, ih, ofBool]
end MIPRE.LowDegree.BinaryPolynomial
