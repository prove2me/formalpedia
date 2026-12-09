-- Prove2me | solution 1 for WoodallTropicalFarkas.four_corner_exact_identity
-- status  : ACCEPTED   (prove)
-- author  : @airr.science
-- created : 2026-12-09T19:50:13.506431+00:00
-- url     : https://prove2.me/submissions/3a4f406d-b442-4154-b4bc-9172ec8b0293

import Definitions.hex_f6.hex_9b.Def_WoodallTropicalFarkas_801TVZ

open WoodallTropicalFarkas

theorem solution
    (m00 m01 m02 m03 m10 m11 m12 m13 m20 m21 m22 m23 m30 m31 m32 m33 : Int)
    (n0 n1 n2 n3 : Int)
    (c00 c01 c02 c10 c11 c12 c20 c21 c22 c30 c31 c32 : Int)
    (b0 b1 b2 b3 rho : Int)
    (hc0 : c00 + c10 + c20 + c30 = rho)
    (hc1 : c01 + c11 + c21 + c31 = rho)
    (hc2 : c02 + c12 + c22 + c32 = rho)
    (hs0 : m00 + m01 + m02 + m03 = 3 * n0 + 4 * (c00 + c01 + c02))
    (hs1 : m10 + m11 + m12 + m13 = 3 * n1 + 4 * (c10 + c11 + c12))
    (hs2 : m20 + m21 + m22 + m23 = 3 * n2 + 4 * (c20 + c21 + c22))
    (hs3 : m30 + m31 + m32 + m33 = 3 * n3 + 4 * (c30 + c31 + c32))
    (ht0 : m00 + m10 + m20 + m30 = 3 * b0)
    (ht1 : m01 + m11 + m21 + m31 = 3 * b1)
    (ht2 : m02 + m12 + m22 + m32 = 3 * b2)
    (ht3 : m03 + m13 + m23 + m33 = 3 * b3) :
    5 * phi4 m10 m12 m20 m21 m30 m31 m32 n1 n2 n3
             c10 c11 c12 c20 c21 c22 c30 c31 c32 b1 b2 b3 =
    md4_01_c1 m20 m21 m30 m31 n0 n1 c00 c01 c02 c10 c11 c12 b0 b1
    + md4_02_c0 m10 m12 m30 m32 n0 n2 c00 c01 c02 c20 c21 c22 b0 b2
    + 2 * md4_013_c1 m20 m21 m23 n0 n1 n3 c00 c01 c02 c10 c11 c12 c30 c31 c32 b0 b1 b3
    + 2 * md4_023_c0 m10 m12 m13 n0 n2 n3 c00 c01 c02 c20 c21 c22 c30 c31 c32 b0 b2 b3
    + md4_123_c2 m01 m02 m03 n1 n2 n3 c10 c11 c12 c20 c21 c22 c30 c31 c32 b1 b2 b3
    - 2 * rho
    + (2 * m03 + m10 + 2 * m12 + m20 + 2 * m21 + 2 * m31 + 2 * m32
       + c00 + c01 + 2 * c11 + 2 * c20 + 2 * c32) := by
  unfold phi4 md4_01_c1 md4_02_c0 md4_013_c1 md4_023_c0 md4_123_c2
  omega
