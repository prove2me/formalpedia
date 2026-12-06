-- Prove2me | Definitions.hex_20.hex_49.Def_SscTowerJets
-- name    : SscTowerJets
-- status  : Definition
-- author  : @Soh Kumabe
-- created : 2026-12-05T04:55:01.678719+00:00
-- url     : https://prove2.me/theorems/20496ef4-a13b-584d-9999-e2cffcea1c79
-- title:
--   Linear coordinates of Taylor data in the truncated extension
-- statement:
--   A linear map extracts a single inner and outer power-basis coordinate. Applying it to every coefficient gives a rational parameter polynomial.

import Definitions.hex_71.hex_ca.Def_SscExtension
import Definitions.hex_be.hex_ed.Def_SscLocalJets

namespace Ssc.D1

/-- Projection onto a single U,V-coordinate, as a linear map over the base ring. -/
noncomputable def coordinateLinear {R : Type} [CommRing R] {f : Polynomial R}
    (mon : f.Monic) (ell j i : ℕ) : CoefficientTower f ell →ₗ[R] R :=
  ((Polynomial.lcoeff R i).comp (AdjoinRoot.modByMonicHom mon)).comp
    (((Polynomial.lcoeff (AdjoinRoot f) j).comp
      (AdjoinRoot.modByMonicHom (Polynomial.monic_X_pow ell))).restrictScalars R)

/-- Apply a linear projection independently to every coefficient of the parameter polynomial. -/
noncomputable def projectPolynomial {A : Type} [CommRing A] [Algebra ℚ A]
    (coord : A →ₗ[ℚ] ℚ) (F : Polynomial A) : Polynomial ℚ :=
  ⟨⟨F.toFinsupp.coeff.mapRange coord coord.map_zero⟩⟩

end Ssc.D1


