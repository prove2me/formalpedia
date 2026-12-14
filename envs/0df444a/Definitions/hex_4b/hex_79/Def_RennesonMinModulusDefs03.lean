-- Prove2me | Definitions.hex_4b.hex_79.Def_RennesonMinModulusDefs03
-- name    : RennesonMinModulusDefs03
-- status  : Definition
-- author  : @jarfo
-- created : 2026-12-14T19:29:41.662301+00:00
-- url     : https://prove2.me/theorems/4b79aad5-7a60-5c49-a4fd-b8ea3123af2e
-- title:
--   Definitions for Renneson's minimum-modulus proof, part 3
-- statement:
--   Third part of the definitions used by the Prove2Me port of R. Renneson's Lean proof of the minimum-modulus theorem (hexagon:2612.01482v1). It imports part 2 and adds the definitions needed for the classification and the spectrum (Theorem 1.2):
--   - `Research.Modulus.threshold n` $=2^n-2^{\lfloor\log_2 n\rfloor}$;
--   - `Research.Modulus.foldMap m`, the canonical reduction $\mathbb Z/2m\mathbb Z\to\mathbb Z/m\mathbb Z$ (Section 2);
--   - `Research.Modulus.BinaryForm A`: there is $j<|A|$ with $M+2^j=2^{|A|}$, $2^j\le |A|$, and $A$ is affinely equivalent (unit multiple plus translation) to $\{2^i : 0\le i<|A|\}$ in $\mathbb Z/M\mathbb Z$;
--   - `Research.Modulus.SmallReduction`, the two finite inputs of the reduction: the lower bound `threshold |A| ≤ N` for valid sets of sizes two to five below $2^{|A|}$, and binary form of the projection of every valid six-element set with non-injective doubling modulo $2m<64$.
--
--   The definitions are copied verbatim from the source, commit e6ccf3c, apart from the namespace wrapper.
-- source:
--   R. Renneson, Fonollosa's minimum-modulus conjecture for unique multiset sums, hexagon:2612.01482v1 (2026), https://hexagonmath.org/2612.01482v1; Lean source https://github.com/sidequestbob/fonollosa-minimum-modulus (Apache-2.0), commit e6ccf3c

import Mathlib.Data.Nat.Log
import Mathlib.Data.ZMod.Basic
import Mathlib.Data.ZMod.Units
import Mathlib.Tactic
import Definitions.hex_f8.hex_02.Def_RennesonMinModulusDefs02

namespace Renneson

section -- namespaces
namespace FormalOptimum end FormalOptimum
namespace Research.Modulus.threshold end Research.Modulus.threshold
end

section -- Research
namespace Research

namespace Modulus
open Finset

def threshold (n : ℕ) := 2 ^ n - 2 ^ (Nat.log 2 n)

variable {G H : Type*} [AddCommGroup G] [AddCommGroup H] {k : ℕ}

end Modulus
end Research
end

section -- FormalReduction.Projection
namespace Research.Modulus
open Finset

section FullFiber

variable {N m : ℕ} {A : Finset (ZMod N)}
    {a b : ZMod N} (π : ZMod N →+ ZMod m)

end FullFiber

section Cyclic

variable {N m : ℕ}

/-- The canonical reduction from modulus 2m to modulus m. -/
def foldMap (m : ℕ) : ZMod (2*m) →+* ZMod m :=
  ZMod.castHom (dvd_mul_left m 2) (ZMod m)

end Cyclic
end Research.Modulus
end

section -- FormalReduction.Reduction
namespace Research.Modulus
open Finset

/-- A board equivalent to the first n powers at binary deficit 2^j. -/
def BinaryForm {N : ℕ} (A : Finset (ZMod N)) : Prop :=
  ∃ j : ℕ, j < A.card ∧ N + 2^j = 2^A.card ∧ 2^j ≤ A.card ∧
    AffineEquivalent A (binaryCoins A.card N)

/-- Exactly the small-size consequences needed by the induction.
In the second line only boards with a valid six-label lift are tested. -/
def SmallReduction : Prop :=
  (∀ (N : ℕ) (A : Finset (ZMod N)), 0 < N → 2 ≤ A.card → A.card ≤ 5 →
    N < 2^A.card → Valid A → threshold A.card ≤ N) ∧
  (∀ (m : ℕ) (A : Finset (ZMod (2*m))), 0 < m → m < 32 → A.card = 6 →
    Valid A → ¬ DoubleInj A → BinaryForm (A.image (foldMap m)))

end Research.Modulus
end

end Renneson


