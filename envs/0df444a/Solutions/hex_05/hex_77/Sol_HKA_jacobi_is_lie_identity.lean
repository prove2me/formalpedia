-- Prove2me | solution 1 for HKA.jacobi_is_lie_identity
-- status  : ACCEPTED   (prove)
-- author  : @Meshaal Alenezi
-- created : 2026-12-08T06:53:09.76145+00:00
-- url     : https://prove2.me/submissions/676712fc-ddf8-4a06-9f45-1f7e098cf3c3

import Mathlib
import Definitions.hex_14.hex_00.Def_HKA_Identities

open HKA

theorem solution (K : Type) [CommRing K] (A : Type) [Ring A] [Algebra K A] :
    IsLiePolynomialIdentity K A
      (LiePoly.add
        (LiePoly.bracket (LiePoly.bracket (LiePoly.var 0) (LiePoly.var 1)) (LiePoly.var 2))
        (LiePoly.add
          (LiePoly.bracket (LiePoly.bracket (LiePoly.var 1) (LiePoly.var 2)) (LiePoly.var 0))
          (LiePoly.bracket (LiePoly.bracket (LiePoly.var 2) (LiePoly.var 0)) (LiePoly.var 1)))) := by
  intro f
  simp only [LiePoly.eval]
  noncomm_ring
