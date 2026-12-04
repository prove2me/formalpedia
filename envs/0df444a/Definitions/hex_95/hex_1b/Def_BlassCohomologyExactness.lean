-- Prove2me | Definitions.hex_95.hex_1b.Def_BlassCohomologyExactness
-- name    : BlassCohomologyExactness
-- status  : Definition
-- author  : @LG
-- created : 2026-12-03T21:34:48.971606+00:00
-- url     : https://prove2.me/theorems/951b0713-237b-5d38-abea-8a68f8909789
-- title:
--   Exactness at the family of cosets
-- statement:
--   An abstract interface for the pointed-set exact sequence $H^0(X,H)\to H^0(X,Q)\xrightarrow{\delta}H^1(X,G)$. It records that a family of quotient elements has distinguished connecting value exactly when it lifts to a family in $H$. In the source, $Q_x$ is the left-coset space $H_x/G$; the present interface makes the exactness kernel-image condition explicit, while leaving that concrete quotient construction and the cohomology model as further work.
-- source:
--   Andreas Blass, “Cohomology detects failures of the axiom of choice,” Trans. Amer. Math. Soc. 279 (1983), pp. 260–261, §1. https://doi.org/10.1090/S0002-9947-1983-0704615-7

import Mathlib

namespace BlassChoice

structure H0ExactnessData (X : Type*) where
  H : X → Type*
  Q : X → Type*
  quotient : ∀ x, H x → Q x
  H1 : Type*
  basepoint : H1
  connecting : (∀ x, Q x) → H1
  exact_at_H0Q : ∀ q : (∀ x, Q x),
    connecting q = basepoint ↔
      ∃ h : ∀ x, H x, ∀ x, quotient x (h x) = q x

end BlassChoice


