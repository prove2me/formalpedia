-- Prove2me | solution 2 for EigenvalueLocalizationRootGeometry.prod1_eq_mul_except2
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-12T03:10:35.538989+00:00
-- url     : https://prove2.me/submissions/b1894a4a-5b7b-4f3d-b9cf-dc8e8b2eda08

import Definitions.hex_33.hex_af.Def_EigenvalueLocalizationRootGeometry_8A08AW
import Theorems.hex_44.hex_83.Thm_EigenvalueLocalizationRootGeometry_prod1_eq_mul_except
import Theorems.hex_41.hex_a8.Thm_EigenvalueLocalizationRootGeometry_prodExcept_eq_mul_except2

open EigenvalueLocalizationRootGeometry

theorem solution (x : Nat → Int) (i j : Nat) (hij : i < j) (n : Nat)
    (hi1 : 1 ≤ i) (hjn : j ≤ n) :
    prod1 x n = x i * x j * prodExcept2 x i j n := by
  have h1 := prod1_eq_mul_except x i n hi1 (by omega)
  have h2 := prodExcept_eq_mul_except2 x i j hij n hi1 hjn
  rw [h1, h2]; grind
