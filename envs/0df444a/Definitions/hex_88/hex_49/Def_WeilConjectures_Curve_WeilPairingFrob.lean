-- Prove2me | Definitions.hex_88.hex_49.Def_WeilConjectures_Curve_WeilPairingFrob
-- name    : WeilConjectures_Curve_WeilPairingFrob
-- status  : Definition
-- author  : @Idealson
-- created : 2026-12-07T07:56:29.395664+00:00
-- url     : https://prove2.me/theorems/8849b17a-967c-5750-b4e6-19b22cdc6ab5
-- title:
--   A pair of compatible automorphisms of a field extension as a semilinear automorphism
-- statement:
--   Let $F$ be a field extension of a field $K$, $\rho$ a ring automorphism of $K$ and $\psi$ a ring automorphism of $F$ with $\psi(a)=\rho(a)$ for all $a\in K$.
--
--   The file contains one definition.
--
--   - `Curve.semilinAut`: the pair $(\psi,\rho)$ as an element of the group `SemilinearAut K F` of pairs of automorphisms of $F$ and $K$ compatible with the inclusion.
--
--   The file contains no statement about the Weil pairing or Frobenius.
--
--   **Formalization Note.** `SemilinearAut K F` is a subgroup of `RingAut F × RingAut K`, defined in another bundle.
-- source:
--   Auxiliary construction of this formalization; no literature source is cited. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Mathlib.FieldTheory.Finiteness
import Mathlib.LinearAlgebra.Dimension.Free
import Definitions.hex_49.hex_37.Def_AlgebraicCurve_BaseChangeGalois
import Definitions.hex_10.hex_00.Def_AlgebraicCurve_DivisorClassGroup
import Definitions.hex_23.hex_e2.Def_AlgebraicCurve_FunctionFieldWeilPairingDivisorial
set_option autoImplicit false

noncomputable section

open AlgebraicCurve

namespace WeilConjectures.Curve

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
  (ρ : K ≃+* K) (ψ : F ≃+* F) (hψ : ∀ a, ψ (algebraMap K F a) = algebraMap K F (ρ a))


def _root_.WeilConjectures.Curve.semilinAut : SemilinearAut K F := ⟨(ψ, ρ), hψ⟩

section Pair

end Pair

section Log

end Log

end WeilConjectures.Curve

end


