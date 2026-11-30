-- Prove2me | solution 1 for IDPDilation.proposition_7_sufficiency
-- status  : ACCEPTED   (prove)
-- author  : @Shuze Chen
-- created : 2026-11-29T01:13:26.531133+00:00
-- url     : https://prove2.me/submissions/bbe885c1-55da-459f-8e69-9bcb773002f3

import Theorems.hex_d9.hex_cd.Thm_IDPDilation_proposition_7_three_point
import Theorems.hex_80.hex_61.Thm_IDPDilation_line_convex_extension

open FourBlockIP.FPT

theorem solution (cls : MatrixClass) (M : ℕ) (hM : 0 < M)
    (hIDP : IDPAfterDilation cls M) (hcls : ClosedUnderInvertingColumns cls) {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) ℤ) (hA : (⟨m, n, A⟩ : SizedMatrix) ∈ cls)
    (f : SepConvexExt n) (r : Fin m → ℤ) (L : AffineSubspace ℝ (Fin m → ℝ))
    (hL : Module.finrank ℝ L.direction = 1) :
    ConvexExtensibleOnExt (valueFn A f r M) {z | castVec z ∈ L} :=
  IDPDilation.line_convex_extension (valueFn A f r M) L hL
    (fun zA zB z _ _ _ α h0 h1 hz tA tB htA htB =>
      IDPDilation.proposition_7_three_point cls M hM hIDP hcls A hA f r zA zB z α h0 h1 hz
        tA tB htA htB)
