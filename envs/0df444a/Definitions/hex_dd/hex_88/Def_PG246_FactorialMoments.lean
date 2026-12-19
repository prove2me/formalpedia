-- Prove2me | Definitions.hex_dd.hex_88.Def_PG246_FactorialMoments
-- name    : PG246_FactorialMoments
-- status  : Definition
-- author  : @Rasmus Østergaard
-- created : 2026-12-18T19:19:41.81596+00:00
-- url     : https://prove2.me/theorems/dd88dc2c-84d2-5252-b423-0c85e69e38f4
-- title:
--   Natural factorial moments and signature decoding in the dimension 50 sieve
-- statement:
--   Decode the packed signature of a polynomial term into its multiset of exponents. The integral factorial moment in dimension $k$ sums $\prod_i(A_i+B_i)!$ over all embeddings of two exponent multisets into $k$ coordinates.
-- source:
--   Axiom Math, PrimeGapsLib (Apache 2.0), https://github.com/AxiomMath/PrimeGapsLib/tree/1faa7b14e82ddebc2772dfb9153922f01b106477/PrimeGapsCert/Gap246/Certificate/Fast.lean and Moments/Direct/{Spec,DecodeSound}.lean. Selected definitions.

import Definitions.hex_55.hex_64.Def_PG246_RationalCertificate
import Definitions.hex_10.hex_cd.Def_PG246_Arithmetic
import Mathlib.Data.Multiset.Interval
import Mathlib.Data.Nat.Choose.Multinomial
/-
Copyright (c) 2026 Axiom Math. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Axiom Math
-/

/- Adapted to combine natural factorial moments and packed signature decoding. -/
open scoped Nat
namespace PrimeGaps
/-- The integral factorial moment. -/
def facMomentNat (k : ℕ) (α β : Multiset ℕ) : ℕ :=
  ∑ A ∈ α.embeddings k, ∑ B ∈ β.embeddings k, ∏ i : Fin k, (A i + B i)!

end PrimeGaps

namespace cert246Kernel

/-- Decode a packed signature field into its multiset of positive even exponents. -/
def decodeSig (enc : ℕ) : Multiset ℕ :=
  ↑((List.range (enc % 16)).map fun j ↦ 2 * ((enc >>> (4 * (j + 1))) % 16))

end cert246Kernel

namespace PrimeGaps.Gap246
open cert246Kernel cert246Data
/-- The multiset of parts of signature `g` of the packed signature table `sigEnc`. -/
noncomputable def sigOf (sigEnc g : ℕ) : Multiset ℕ := decodeSig (sigField sigEnc g)

end PrimeGaps.Gap246


