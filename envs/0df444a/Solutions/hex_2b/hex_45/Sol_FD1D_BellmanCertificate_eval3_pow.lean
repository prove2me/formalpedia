-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_pow
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:08:11.871947+00:00
-- url     : https://prove2.me/submissions/00326ec0-f2a0-4aeb-a3f7-7e853e76bdc9

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_86.hex_e2.Thm_FD1D_BellmanCertificate_DPoly_eval_pow
import Theorems.hex_0b.hex_88.Thm_FD1D_BellmanCertificate_eval2_zero
import Theorems.hex_03.hex_3b.Thm_FD1D_BellmanCertificate_eval2_one
import Theorems.hex_f3.hex_29.Thm_FD1D_BellmanCertificate_eval2_add
import Theorems.hex_83.hex_f8.Thm_FD1D_BellmanCertificate_eval2_mul
attribute [local simp] FD1D.BellmanCertificate.eval2_zero
attribute [local simp] FD1D.BellmanCertificate.eval2_one
attribute [local simp] FD1D.BellmanCertificate.eval2_add
attribute [local simp] FD1D.BellmanCertificate.eval2_mul

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (p : Poly3) (u v z : ℝ) (n : ℕ) :
    eval3 (p ^ n) u v z = eval3 p u v z ^ n := by
  apply DPoly.eval_pow
  · exact eval2_zero v z
  · exact eval2_one v z
  · intro a b
    exact eval2_add a b v z
  · intro a b
    exact eval2_mul a b v z
end FD1D.BellmanCertificate
