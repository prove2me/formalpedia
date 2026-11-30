-- Prove2me | solution 1 for FD1D.BellmanCertificate.eval3_neg
-- status  : ACCEPTED   (prove)
-- author  : @marwahaha
-- created : 2026-11-27T14:04:53.683311+00:00
-- url     : https://prove2.me/submissions/7ffbd358-8efc-45f9-8327-8380a26a1dbb

import Mathlib
import Definitions.hex_e7.hex_81.Def_FD1D_PolynomialCertificate
import Theorems.hex_23.hex_db.Thm_FD1D_BellmanCertificate_DPoly_eval_neg
import Theorems.hex_8e.hex_32.Thm_FD1D_BellmanCertificate_eval2_neg
attribute [local simp] FD1D.BellmanCertificate.eval2_neg

set_option autoImplicit true
open FD1D
open FD1D.BellmanCertificate
namespace FD1D.BellmanCertificate
theorem _root_.solution (p : Poly3) (u v z : ℝ) :
    eval3 (-p) u v z = -eval3 p u v z := by
  apply DPoly.eval_neg
  intro a
  exact eval2_neg a v z
end FD1D.BellmanCertificate
