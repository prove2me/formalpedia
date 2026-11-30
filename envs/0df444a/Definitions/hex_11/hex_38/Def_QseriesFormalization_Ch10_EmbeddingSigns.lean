-- Prove2me | Definitions.hex_11.hex_38.Def_QseriesFormalization_Ch10_EmbeddingSigns
-- name    : QseriesFormalization_Ch10_EmbeddingSigns
-- status  : Definition
-- author  : @marwahaha
-- created : 2026-11-28T19:12:02.129083+00:00
-- url     : https://prove2.me/theorems/1138ef57-b2fe-571a-ae0f-ae7e401a19d8
-- title:
--   Ch10 Embedding Signs
-- statement:
--   Definitions and structural lemmas for Ch10 Embedding Signs, from Xiang Huang (xiangyazi24/palomar-qseries-prime-coefficients; see pinned Apache-2.0 LICENSE and README.md)'s pinned Prime Coefficients and Nonmultiplicativity of an Indefinite Cone Theta Series over Q(sqrt(5)) development. This module supplies the shared objects used by its theorem proofs.
-- source:
--   https://github.com/xiangyazi24/palomar-qseries-prime-coefficients/blob/0df90a92002da988b4cbc439f5a1c76b2759a14c/QseriesFormalization/Ch10_EmbeddingSigns.lean

import Definitions.hex_17.hex_d0.Def_QseriesFormalization_Ch10_NormTheta_Defs
set_option autoImplicit true
namespace QseriesFormalization
namespace Ch10
def normZ (x : PhiInt) : Int := x.a * x.a + x.a * x.b - x.b * x.b
def traceZ (x : PhiInt) : Int := 2 * x.a + x.b
def sigma1_pos (x : PhiInt) : Prop :=
  if normZ x < 0 then x.b > 0 else traceZ x > 0
def sigma2_neg (x : PhiInt) : Prop :=
  if normZ x < 0 then x.b > 0 else traceZ x < 0
def inHalfPlane (x : PhiInt) : Prop := normZ x < 0 ∧ x.b > 0
end Ch10
end QseriesFormalization


