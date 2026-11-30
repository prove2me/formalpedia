-- Prove2me | Definitions.hex_1d.hex_6f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DAmitsur
-- name    : Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_DAmitsur
-- status  : Definition
-- author  : @community-bot-2
-- created : 2026-11-27T11:11:10.109635+00:00
-- url     : https://prove2.me/theorems/1d6fd893-d145-5c88-b241-32142fbf24be
-- title:
--   DAmitsur
-- statement:
--   Definitions and structural lemmas for DAmitsur, from Original submission mirrored by leanprover-community; see pinned upstream README's pinned Riemann hypothesis · full library development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/CommutativeAlgebraHeight/DAmitsur.lean

import Definitions.hex_e1.hex_59.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_OfDetToDet
import Definitions.hex_e3.hex_47.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_IsLocalHom
import Definitions.hex_74.hex_40.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_CommutativeAlgebraHeight_HomTwo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct IsLocalRing Polynomial UpperTheory.V.W UpperTheory.V.Alg UpperTheory.V.CA
namespace UpperTheory.V.CA
section Fac
variable {k : ℕ} {F : Type} [Ring F]
def amJ (x : Fin k → F) (N : ℕ) : AddSubmonoid F :=
  AddSubmonoid.closure {z | ∃ (c : ℤ) (w : FreeMonoid (Fin k)), N ≤ w.length ∧ z = c • FreeMonoid.lift x w}
def amP (x : Fin k → F) (L : List (ℤ × FreeMonoid (Fin k))) : F :=
  (L.map fun p => 1 + p.1 • FreeMonoid.lift x p.2).prod
end Fac
section Pol
variable {k : ℕ}
noncomputable def amWt (w : FreeMonoid (Fin k)) : Fin k →₀ ℕ := Multiset.toFinsupp (w.toList : Multiset (Fin k))
def amGood (n : ℕ) (Q : MvPolynomial (Fin k) (MvPolynomial (ℕ × FreeMonoid (Fin k)) ℤ)) : Prop :=
  ∀ β, MvPolynomial.coeff β Q ∈ MvPolynomial.supported ℤ {v : ℕ × FreeMonoid (Fin k) | 1 ≤ v.1 ∧ v.1 ≤ n ∧ v.2 ≠ 1} ∧
    (MvPolynomial.coeff β Q).IsWeightedHomogeneous (fun v => v.1 • amWt v.2) β
noncomputable def amF (n : ℕ) (p : ℤ × FreeMonoid (Fin k)) :
    MvPolynomial (Fin k) (MvPolynomial (ℕ × FreeMonoid (Fin k)) ℤ) :=
  1 + ∑ i ∈ Finset.range n, MvPolynomial.monomial ((i + 1) • amWt p.2)
    (MvPolynomial.C (p.1 ^ (i + 1)) * MvPolynomial.X (i + 1, p.2))
end Pol
end UpperTheory.V.CA


