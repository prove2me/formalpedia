-- Prove2me | solution 2 for WeilConjectures.exists_toMatrix_diag_of_unit_fac
-- status  : ACCEPTED   (prove)
-- author  : @pageman
-- created : 2026-11-28T09:23:26.211401+00:00
-- url     : https://prove2.me/submissions/9a2dd85d-ac9a-408f-90d9-3c74d14d6839

import Mathlib

/-!
A64c / 0-child REV-COB (Alpoge wormhole): invert Proved `exists_unit_cob_of_toMatrix_diagonal`
(`503effa6`) via `Matrix.toLinearEquiv'` + `LinearMap.toMatrix_map_{left,right}`.

From unit-det `P,Q` with `P * M * Q = diag(a)`, set `E := Pi.basisFun`,
`bTgt := E.map eP.symm`, `bSrc := E.map eQ` where `eP/eQ = toLinearEquiv'`. Then

```
toMatrix bSrc bTgt (toLin' M)
  = toMatrix E E (eP ∘ₗ toLin' M ∘ₗ eQ)
  = toMatrix E E (toLin' (P * M * Q))
  = P * M * Q = diag(a).
```
-/

open Matrix Module

theorem solution
    {K ι : Type*} [Field K] [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι (Polynomial K)} {a : ι → Polynomial K}
    {P Q : Matrix ι ι (Polynomial K)}
    (hP : IsUnit P.det) (hQ : IsUnit Q.det)
    (h : P * M * Q = Matrix.diagonal a) :
    ∃ (bSrc bTgt : Module.Basis ι (Polynomial K) (ι → Polynomial K)),
      LinearMap.toMatrix bSrc bTgt (Matrix.toLin' M) = Matrix.diagonal a := by
  classical
  set E := Pi.basisFun (Polynomial K) ι with hE
  have hPu : IsUnit P := (Matrix.isUnit_iff_isUnit_det _).2 hP
  have hQu : IsUnit Q := (Matrix.isUnit_iff_isUnit_det _).2 hQ
  let : Invertible P := hPu.invertible
  let : Invertible Q := hQu.invertible
  let eP := P.toLinearEquiv' ‹Invertible P›
  let eQ := Q.toLinearEquiv' ‹Invertible Q›
  let bTgt := E.map eP.symm
  let bSrc := E.map eQ
  have heP : (eP : (ι → Polynomial K) →ₗ[Polynomial K] ι → Polynomial K) = toLin' P :=
    toLinearEquiv'_apply P _
  have heQ : (eQ : (ι → Polynomial K) →ₗ[Polynomial K] ι → Polynomial K) = toLin' Q :=
    toLinearEquiv'_apply Q _
  refine ⟨bSrc, bTgt, ?_⟩
  calc LinearMap.toMatrix bSrc bTgt (toLin' M)
      = LinearMap.toMatrix E bTgt
          (toLin' M ∘ₗ (eQ : (ι → Polynomial K) →ₗ[Polynomial K] _)) := by
          simpa [bSrc] using
            (LinearMap.toMatrix_map_left (v₁ := E) (v₂ := bTgt) (toLin' M) eQ)
    _ = LinearMap.toMatrix E E
          ((eP.symm.symm : (ι → Polynomial K) →ₗ[Polynomial K] _) ∘ₗ
            (toLin' M ∘ₗ (eQ : (ι → Polynomial K) →ₗ[Polynomial K] _))) := by
          simpa [bTgt] using
            (LinearMap.toMatrix_map_right (v₁ := E) (v₂ := E)
              (toLin' M ∘ₗ (eQ : (ι → Polynomial K) →ₗ[Polynomial K] _)) eP.symm)
    _ = LinearMap.toMatrix E E
          ((eP : (ι → Polynomial K) →ₗ[Polynomial K] _) ∘ₗ toLin' M ∘ₗ
            (eQ : (ι → Polynomial K) →ₗ[Polynomial K] _)) := by
          simp
    _ = LinearMap.toMatrix E E (toLin' P ∘ₗ toLin' M ∘ₗ toLin' Q) := by
          rw [heP, heQ]
    _ = LinearMap.toMatrix E E (toLin' (P * M * Q)) := by
          rw [toLin'_mul, toLin'_mul, LinearMap.comp_assoc]
    _ = P * M * Q := by
          rw [hE, LinearMap.toMatrix_eq_toMatrix', LinearMap.toMatrix'_toLin']
    _ = Matrix.diagonal a := h
